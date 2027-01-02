import Statement

/-! Tools for authors of metric TSP proofs. Not trusted, and not part of any target. Each one turns a machine that an author has into the
machine that `HasRatio` asks for.
1. `restrict`: a machine for more inputs than ours also works for ours.
2. `finiteAlphabets`: each machine has a copy whose stack alphabets are all finite, so that condition costs nothing.
3. `ignoreBits`: a machine that reads only the instance has a copy that reads the random bits too and ignores them.
4. `hasRatio_of_lists`: a randomized algorithm on lists of numbers, as in Mathlib's encoding of pairs, gives `HasRatio r`.
5. `hasRatio_of_deterministic`: a deterministic algorithm on lists of numbers gives `HasRatio r`. -/
namespace BigOSpeedrun.MetricTSP.Tools

open Turing Computability StateTransition Function

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}

/-! ### 1. Fewer inputs -/

/-- The machine of `f` computes each `f'` whose inputs and outputs are written like some inputs and outputs of `f`. -/
def restrict (M : TM2ComputableInPolyTime ea eb f) {α' β' : Type} {ea' : α' → List αΓ} {eb' : β' → List βΓ} {f' : α' → β'}
    (g : α' → α) (hin : ∀ x, ea' x = ea (g x)) (hout : ∀ x, eb' (f' x) = eb (f (g x))) :
    TM2ComputableInPolyTime ea' eb' f' where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := M.time
  outputsFun x := by rw [hin, hout]; exact M.outputsFun (g x)

theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s = ⟨some tm.main, tm.initialState, update (fun _ => []) tm.k₀ s⟩ := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s = ⟨none, tm.initialState, update (fun _ => []) tm.k₁ s⟩ := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

theorem map_comp {A B C : Type} {u : A → B} {w : B → C} {z : A → C} (H : ∀ x, w (u x) = z x) (l : List A) :
    (l.map u).map w = l.map z := by
  rw [List.map_map]; exact congrArg (fun q => List.map q l) (funext H)

/-! ### 2. Finite alphabets -/

section Finite
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The symbols that a statement can push on the stack `k`. -/
def pushed (k : K) : TM2.Stmt Γ Λ σ → Set (Γ k)
  | .push k' g q => {x | ∃ (h : k' = k) (s : σ), h ▸ g s = x} ∪ pushed k q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushed k q
  | .branch _ q₁ q₂ => pushed k q₁ ∪ pushed k q₂
  | .goto _ | .halt => ∅

theorem pushed_finite [Finite σ] (k : K) (q : TM2.Stmt Γ Λ σ) : (pushed k q).Finite := by
  induction q with
  | push k' g q ih =>
    refine Set.Finite.union ?_ ih
    by_cases h : k' = k
    · subst h
      exact (Set.finite_range g).subset (by rintro x ⟨_, s, rfl⟩; exact ⟨s, rfl⟩)
    · exact Set.finite_empty.subset (by rintro x ⟨h', _⟩; exact h h')
  | peek _ _ q ih | pop _ _ q ih | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ | halt => exact Set.finite_empty

variable (S : ∀ k, Set (Γ k))

/-- The same statement on smaller alphabets that hold every symbol it pushes. -/
def shrink : (q : TM2.Stmt Γ Λ σ) → (∀ k, pushed k q ⊆ S k) → TM2.Stmt (fun k => S k) Λ σ
  | .push k g q, h => .push k (fun s => ⟨g s, h k (Or.inl ⟨rfl, s, rfl⟩)⟩) (shrink q fun k' => Set.subset_union_right.trans (h k'))
  | .peek k g q, h => .peek k (fun s x => g s (x.map Subtype.val)) (shrink q h)
  | .pop k g q, h => .pop k (fun s x => g s (x.map Subtype.val)) (shrink q h)
  | .load g q, h => .load g (shrink q h)
  | .branch p q₁ q₂, h => .branch p (shrink q₁ fun k => Set.subset_union_left.trans (h k))
      (shrink q₂ fun k => Set.subset_union_right.trans (h k))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

/-- A configuration on the smaller alphabets, read on the original ones. -/
def widen (c : TM2.Cfg (fun k => S k) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem widen_update (k : K) (l : List (S k)) (T : ∀ k, List (S k)) :
    (fun k' => (update T k l k').map Subtype.val) = update (fun k' => (T k').map Subtype.val) k (l.map Subtype.val) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [h]

theorem widen_stepAux (q : TM2.Stmt Γ Λ σ) (h : ∀ k, pushed k q ⊆ S k) (v : σ) (T : ∀ k, List (S k)) :
    widen S (TM2.stepAux (shrink S q h) v T) = TM2.stepAux q v fun k => (T k).map Subtype.val := by
  induction q generalizing v T with
  | push k g q ih => simp only [shrink, TM2.stepAux, ih, widen_update, List.map_cons]
  | peek k g q ih => simp only [shrink, TM2.stepAux, List.head?_map]; exact ih _ _ _
  | pop k g q ih =>
    simp only [shrink, TM2.stepAux, List.head?_map]
    exact (ih _ _ _).trans (by rw [widen_update, List.map_tail])
  | load g q ih => simp only [shrink, TM2.stepAux]; exact ih _ _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [shrink, TM2.stepAux]
    cases p v
    · exact ih₂ _ v T
    · exact ih₁ _ v T
  | goto l => rfl
  | halt => rfl

omit [DecidableEq K] in
theorem widen_injective : Injective (widen S (Λ := Λ) (σ := σ)) := by
  rintro ⟨l, v, T⟩ ⟨l', v', T'⟩ h
  simp only [widen, TM2.Cfg.mk.injEq] at h ⊢
  refine ⟨h.1, h.2.1, funext fun k => ?_⟩
  exact List.map_injective_iff.mpr Subtype.val_injective (congrFun h.2.2 k)

end Finite

/-- If each step of `F` is a step of `G` under the map `e`, then runs are mapped to runs. -/
theorem iterate_map {A B : Type*} {F : A → Option A} {G : B → Option B} (e : A → B) (h : ∀ a, G (e a) = (F a).map e) (n : ℕ)
    (a : Option A) : (flip bind G)^[n] (a.map e) = ((flip bind F)^[n] a).map e := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, ← ih]
    congr 1
    cases a with
    | none => rfl
    | some a => exact h a

/-- The alphabets that the copy uses: the input and the output alphabet, and on each other stack the symbols that the program pushes. -/
def small (tm : FinTM2) (k : tm.K) : Set (tm.Γ k) :=
  {_x | k = tm.k₀ ∨ k = tm.k₁} ∪ ⋃ l, pushed k (tm.m l)

/-- A copy of the machine on the alphabets `small`. -/
noncomputable def shrinkTM (tm : FinTM2) : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ k := small tm k
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  Γk₀Fin := @Fintype.ofInjective _ _ tm.Γk₀Fin (Subtype.val : small tm tm.k₀ → tm.Γ tm.k₀) Subtype.val_injective
  m l := shrink (small tm) (tm.m l) fun _ => (Set.subset_iUnion (fun l => pushed _ (tm.m l)) l).trans Set.subset_union_right

theorem widen_initList (tm : FinTM2) (s : List (small tm tm.k₀)) :
    widen (small tm) (initList (shrinkTM tm) s) = initList tm (s.map Subtype.val) := by
  exact (congrArg (widen (small tm)) (initList_eq (shrinkTM tm) s)).trans
    ((congrArg (TM2.Cfg.mk _ _) (widen_update (small tm) tm.k₀ s fun _ => [])).trans (initList_eq tm _).symm)

theorem widen_haltList (tm : FinTM2) (s : List (small tm tm.k₁)) :
    widen (small tm) (haltList (shrinkTM tm) s) = haltList tm (s.map Subtype.val) := by
  exact (congrArg (widen (small tm)) (haltList_eq (shrinkTM tm) s)).trans
    ((congrArg (TM2.Cfg.mk _ _) (widen_update (small tm) tm.k₁ s fun _ => [])).trans (haltList_eq tm _).symm)

theorem widen_step (tm : FinTM2) (c : (shrinkTM tm).Cfg) :
    tm.step (widen (small tm) c) = ((shrinkTM tm).step c).map (widen (small tm)) := by
  rcases c with ⟨_ | l, v, T⟩
  · rfl
  · exact congrArg some (widen_stepAux (small tm) (tm.m l) _ v T).symm

/-- Each machine has a copy whose stack alphabets are all finite. -/
theorem finiteAlphabets [Finite βΓ] (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let ei : small M.tm M.tm.k₀ ≃ M.tm.Γ M.tm.k₀ := Equiv.subtypeUnivEquiv fun _ => Or.inl (Or.inl rfl)
  let eo : small M.tm M.tm.k₁ ≃ M.tm.Γ M.tm.k₁ := Equiv.subtypeUnivEquiv fun _ => Or.inl (Or.inr rfl)
  refine ⟨{ tm := shrinkTM M.tm
            inputAlphabet := ei.trans M.inputAlphabet
            outputAlphabet := eo.trans M.outputAlphabet
            time := M.time
            outputsFun := fun a =>
              { steps := (M.outputsFun a).steps
                steps_le_m := (M.outputsFun a).steps_le_m
                evals_in_steps := ?_ } }, fun k => ?_⟩
  · apply Option.map_injective (widen_injective (small M.tm))
    have e1 : widen (small M.tm) (initList (shrinkTM M.tm) ((ea a).map (ei.trans M.inputAlphabet).invFun)) =
        initList M.tm ((ea a).map M.inputAlphabet.invFun) :=
      (widen_initList _ _).trans (congrArg _ (map_comp (fun _ => rfl) _))
    have e2 : widen (small M.tm) (haltList (shrinkTM M.tm) ((eb (f a)).map (eo.trans M.outputAlphabet).invFun)) =
        haltList M.tm ((eb (f a)).map M.outputAlphabet.invFun) :=
      (widen_haltList _ _).trans (congrArg _ (map_comp (fun _ => rfl) _))
    have h1 := iterate_map (widen (small M.tm)) (widen_step M.tm) (M.outputsFun a).steps
      (some (initList (shrinkTM M.tm) ((ea a).map (ei.trans M.inputAlphabet).invFun)))
    refine h1.symm.trans ?_
    exact (congrArg (fun z => (flip bind M.tm.step)^[(M.outputsFun a).steps] (some z)) e1).trans
      ((M.outputsFun a).evals_in_steps.trans (congrArg some e2.symm))
  · show Finite (small M.tm k)
    by_cases h0 : k = M.tm.k₀
    · subst h0
      have := M.tm.Γk₀Fin
      infer_instance
    by_cases h1 : k = M.tm.k₁
    · subst h1
      have := Finite.of_equiv _ M.outputAlphabet.symm
      infer_instance
    have := M.tm.ΛFin
    have := M.tm.σFin
    refine Set.Finite.to_subtype (Set.Finite.union (Set.finite_empty.subset ?_) (Set.finite_iUnion fun l => pushed_finite k _))
    rintro x (h | h)
    · exact h0 h
    · exact h1 h

/-! ### 3. Random bits that the machine ignores -/

section Ignore
variable {R : Type} [Fintype αΓ] [Fintype R] [Inhabited αΓ]

/-- The alphabets of the new machine: those of the old one, the new input stack (`false`) and a stack for the instance (`true`). -/
abbrev Γs (tm : FinTM2) (αΓ R : Type) : tm.K ⊕ Bool → Type
  | .inl k => tm.Γ k
  | .inr false => αΓ ⊕ R
  | .inr true => αΓ

/-- The symbol of the instance that the state holds. -/
def sym : Option (αΓ ⊕ R) → αΓ
  | some (.inl x) => x
  | _ => default

/-- The old program, which does not use the two new stacks. -/
def lift (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (Γs tm αΓ R) (tm.Λ ⊕ Bool) (tm.σ × Option (αΓ ⊕ R))
  | .push k g q => .push (.inl k) (fun s => g s.1) (lift tm q)
  | .peek k g q => .peek (.inl k) (fun s x => (g s.1 x, s.2)) (lift tm q)
  | .pop k g q => .pop (.inl k) (fun s x => (g s.1 x, s.2)) (lift tm q)
  | .load g q => .load (fun s => (g s.1, s.2)) (lift tm q)
  | .branch p q₁ q₂ => .branch (fun s => p s.1) (lift tm q₁) (lift tm q₂)
  | .goto l => .goto fun s => .inl (l s.1)
  | .halt => .halt

/-- Phase `false`: take one symbol of the input. Keep it when it belongs to the instance. -/
def readInput (tm : FinTM2) : TM2.Stmt (Γs tm αΓ R) (tm.Λ ⊕ Bool) (tm.σ × Option (αΓ ⊕ R)) :=
  .pop (.inr false) (fun s x => (s.1, x)) <| .branch (fun s => s.2.isNone) (.goto fun _ => .inr true) <|
    .branch (fun s => (s.2.bind Sum.getLeft?).isSome) (.push (.inr true) (fun s => sym s.2) (.goto fun _ => .inr false))
      (.goto fun _ => .inr false)

/-- Phase `true`: put one symbol of the instance on the old input stack. -/
def moveInstance (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ αΓ) : TM2.Stmt (Γs tm αΓ R) (tm.Λ ⊕ Bool) (tm.σ × Option (αΓ ⊕ R)) :=
  .pop (.inr true) (fun s x => (s.1, x.map Sum.inl)) <| .branch (fun s => s.2.isNone) (.goto fun _ => .inl tm.main) <|
    .push (.inl tm.k₀) (fun s => e.symm (sym s.2)) (.goto fun _ => .inr true)

/-- Phase `false`: read the input to its end, and keep the instance. Phase `true`: put the instance on the old input stack. Then run the
old machine. -/
def skipTM (tm : FinTM2) (e : tm.Γ tm.k₀ ≃ αΓ) (R : Type) [Fintype R] : FinTM2 where
  K := tm.K ⊕ Bool
  kFin := by have := tm.kFin; infer_instance
  k₀ := .inr false
  k₁ := .inl tm.k₁
  Γ := Γs tm αΓ R
  Λ := tm.Λ ⊕ Bool
  main := .inr false
  ΛFin := by have := tm.ΛFin; infer_instance
  σ := tm.σ × Option (αΓ ⊕ R)
  initialState := (tm.initialState, none)
  σFin := by have := tm.σFin; infer_instance
  Γk₀Fin := inferInstanceAs (Fintype (αΓ ⊕ R))
  m
    | .inl l => lift tm (tm.m l)
    | .inr false => readInput tm
    | .inr true => moveInstance tm e

variable (tm : FinTM2)

/-- The stacks of the new machine. -/
def stks (T : ∀ k, List (tm.Γ k)) (i : List (αΓ ⊕ R)) (t : List αΓ) : ∀ k, List (Γs tm αΓ R k)
  | .inl k => T k
  | .inr false => i
  | .inr true => t

variable (T : ∀ k, List (tm.Γ k)) (i i' : List (αΓ ⊕ R)) (t t' : List αΓ)

omit [Fintype αΓ] [Fintype R] [Inhabited αΓ] in
theorem update_old (k : tm.K) (l : List (tm.Γ k)) :
    update (stks tm T i t) (.inl k) l = stks tm (update T k l) i t := by
  funext k'
  rcases k' with k' | _ | _
  · by_cases h : k' = k
    · subst h; simp [stks]
    · simp [stks, h]
  · simp [stks]
  · simp [stks]

omit [Fintype αΓ] [Fintype R] [Inhabited αΓ] in
theorem update_in : update (stks tm T i t) (.inr false) i' = stks tm T i' t := by
  funext k'; rcases k' with k' | _ | _ <;> simp [stks]

omit [Fintype αΓ] [Fintype R] [Inhabited αΓ] in
theorem update_mid : update (stks tm T i t) (.inr true) t' = stks tm T i t' := by
  funext k'; rcases k' with k' | _ | _ <;> simp [stks]

/-- A configuration of the old machine inside the new one. -/
def inside (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg (Γs tm αΓ R) (tm.Λ ⊕ Bool) (tm.σ × Option (αΓ ⊕ R)) :=
  ⟨c.l.map Sum.inl, (c.var, none), stks tm c.stk [] []⟩

theorem lift_stepAux (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) :
    TM2.stepAux (lift tm q) (v, (none : Option (αΓ ⊕ R))) (stks tm T [] []) = inside tm (TM2.stepAux q v T) := by
  induction q generalizing v T with
  | push k g q ih => simp only [lift, TM2.stepAux, update_old]; exact ih _ _
  | peek k g q ih => simp only [lift, TM2.stepAux]; exact ih _ _
  | pop k g q ih => simp only [lift, TM2.stepAux, update_old]; exact ih _ _
  | load g q ih => simp only [lift, TM2.stepAux]; exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [lift, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto l => rfl
  | halt => rfl

variable (e : tm.Γ tm.k₀ ≃ αΓ)

theorem inside_step (c : tm.Cfg) :
    (skipTM tm e R).step (inside tm c) = (tm.step c).map (inside tm) := by
  rcases c with ⟨_ | l, v, T⟩
  · rfl
  · exact congrArg some (lift_stepAux tm T (tm.m l) v)

/-- Phase `false`. -/
theorem phase_in (v : tm.σ) (o : Option (αΓ ⊕ R)) :
    (flip bind (skipTM tm e R).step)^[i.length + 1] (some ⟨some (.inr false), (v, o), stks tm T i t⟩) =
      some ⟨some (.inr true), (v, none), stks tm T [] ((i.filterMap Sum.getLeft?).reverse ++ t)⟩ := by
  have one (i : List (αΓ ⊕ R)) (t : List αΓ) (o : Option (αΓ ⊕ R)) :
      flip bind (skipTM tm e R).step (some ⟨some (.inr false), (v, o), stks tm T i t⟩) =
        some (TM2.stepAux (readInput tm) (v, o) (stks tm T i t)) := rfl
  induction i generalizing t o with
  | nil =>
    refine (one _ _ _).trans (congrArg some ?_)
    simp [readInput, stks, update_in]
    rfl
  | cons x i ih =>
    rw [List.length_cons, iterate_succ_apply, one]
    rcases x with x | x
    · have : TM2.stepAux (readInput tm) (v, o) (stks tm T (.inl x :: i) t) =
          ⟨some (.inr false), (v, some (.inl x)), stks tm T i (x :: t)⟩ := by
        simp [readInput, stks, update_in, update_mid, sym]
      rw [this]
      refine (ih _ _).trans (congrArg (fun q => some (TM2.Cfg.mk (some (.inr true)) (v, none) (stks tm T [] q) : TM2.Cfg (Γs tm αΓ R) (tm.Λ ⊕ Bool) _)) ?_)
      show (i.filterMap Sum.getLeft?).reverse ++ (x :: t) = ((.inl x :: i).filterMap Sum.getLeft?).reverse ++ t
      simp
    · have : TM2.stepAux (readInput tm) (v, o) (stks tm T (.inr x :: i) t) =
          ⟨some (.inr false), (v, some (.inr x)), stks tm T i t⟩ := by
        simp [readInput, stks, update_in]
      rw [this]
      refine (ih _ _).trans (congrArg (fun q => some (TM2.Cfg.mk (some (.inr true)) (v, none) (stks tm T [] q) : TM2.Cfg (Γs tm αΓ R) (tm.Λ ⊕ Bool) _)) ?_)
      show (i.filterMap Sum.getLeft?).reverse ++ t = ((.inr x :: i).filterMap Sum.getLeft?).reverse ++ t
      rfl

/-- Phase `true`. -/
theorem phase_mid (v : tm.σ) (o : Option (αΓ ⊕ R)) :
    (flip bind (skipTM tm e R).step)^[t.length + 1] (some ⟨some (.inr true), (v, o), stks tm T [] t⟩) =
      some ⟨some (.inl tm.main), (v, none), stks tm (update T tm.k₀ ((t.map e.symm).reverse ++ T tm.k₀)) [] []⟩ := by
  have one (T : ∀ k, List (tm.Γ k)) (t : List αΓ) (o : Option (αΓ ⊕ R)) :
      flip bind (skipTM tm e R).step (some ⟨some (.inr true), (v, o), stks tm T [] t⟩) =
        some (TM2.stepAux (moveInstance tm e) (v, o) (stks tm T [] t)) := rfl
  induction t generalizing T o with
  | nil =>
    refine (one _ _ _).trans (congrArg some ?_)
    simp [moveInstance, stks, update_mid]
    rfl
  | cons x t ih =>
    rw [List.length_cons, iterate_succ_apply, one]
    have : TM2.stepAux (moveInstance tm e) (v, o) (stks tm T [] (x :: t)) =
        ⟨some (.inr true), (v, some (.inl x)), stks tm (update T tm.k₀ (e.symm x :: T tm.k₀)) [] t⟩ := by
      simp [moveInstance, stks, update_old, update_mid, sym]
    rw [this]
    refine (ih _ _).trans (congrArg (fun q => some (TM2.Cfg.mk (some (.inl tm.main)) (v, none) (stks tm q [] []) : TM2.Cfg (Γs tm αΓ R) (tm.Λ ⊕ Bool) _)) ?_)
    show update (update T tm.k₀ (e.symm x :: T tm.k₀)) tm.k₀ _ = update T tm.k₀ _
    simp

theorem eval_mono (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  gcongr

/-- A machine that reads only the instance has a copy that reads random bits after it and ignores them. -/
theorem ignoreBits (M : TM2ComputableInPolyTime ea eb f) (hM : ∀ k, Finite (M.tm.Γ k)) :
    ∃ M' : TM2ComputableInPolyTime (fun x : α × List R => (ea x.1).map Sum.inl ++ x.2.map Sum.inr) eb (fun x => f x.1),
      ∀ k, Finite (M'.tm.Γ k) := by
  refine ⟨{ tm := skipTM M.tm M.inputAlphabet R
            inputAlphabet := Equiv.refl (αΓ ⊕ R)
            outputAlphabet := M.outputAlphabet
            time := M.time + 2 * Polynomial.X + 2
            outputsFun := fun x =>
              { steps := (M.outputsFun x.1).steps + ((ea x.1).length + 1 + (((ea x.1).map Sum.inl ++ x.2.map Sum.inr).length + 1))
                steps_le_m := ?_
                evals_in_steps := ?_ } }, fun k => ?_⟩
  · set i : List (αΓ ⊕ R) := (ea x.1).map Sum.inl ++ x.2.map Sum.inr with hi
    have hf : i.filterMap Sum.getLeft? = ea x.1 := by
      simp [hi, List.filterMap_append, List.filterMap_map, Function.comp_def]
    have h0 : initList (skipTM M.tm M.inputAlphabet R) (i.map (Equiv.refl (αΓ ⊕ R)).invFun) =
        ⟨some (.inr false), (M.tm.initialState, none), stks M.tm (fun _ => []) i []⟩ := by
      refine (initList_eq _ _).trans (congrArg (TM2.Cfg.mk _ _) ?_)
      refine Eq.trans ?_ (update_in M.tm (fun _ => []) ([] : List (αΓ ⊕ R)) i [])
      refine congrArg₂ (fun a b => update a (Sum.inr false) b) ?_ (List.map_id i)
      funext k; rcases k with k | _ | _ <;> rfl
    have h1 := phase_in M.tm (fun _ => []) i [] M.inputAlphabet M.tm.initialState none
    have h2 := phase_mid (R := R) M.tm (fun _ => []) (ea x.1).reverse M.inputAlphabet M.tm.initialState none
    have h3 := iterate_map (inside (R := R) M.tm) (inside_step M.tm M.inputAlphabet) (M.outputsFun x.1).steps
      (some (initList M.tm ((ea x.1).map M.inputAlphabet.invFun)))
    have h4 : (⟨some (.inl M.tm.main), (M.tm.initialState, none), stks M.tm (update (fun _ => []) M.tm.k₀
        (((ea x.1).reverse.map M.inputAlphabet.symm).reverse ++ [])) [] []⟩ : TM2.Cfg (Γs M.tm αΓ R) _ _) =
        inside M.tm (initList M.tm ((ea x.1).map M.inputAlphabet.invFun)) := by
      rw [initList_eq, List.append_nil, ← List.map_reverse, List.reverse_reverse]
      rfl
    have h5 : inside (R := R) M.tm (haltList M.tm ((eb (f x.1)).map M.outputAlphabet.invFun)) =
        haltList (skipTM M.tm M.inputAlphabet R) ((eb (f x.1)).map M.outputAlphabet.invFun) := by
      rw [haltList_eq]
      refine Eq.trans ?_ (haltList_eq (skipTM M.tm M.inputAlphabet R) ((eb (f x.1)).map M.outputAlphabet.invFun)).symm
      refine congrArg (TM2.Cfg.mk _ _) ((update_old M.tm _ _ _ _ _).symm.trans ?_)
      refine congrArg (fun a => update a (Sum.inl M.tm.k₁) _) ?_
      funext k; rcases k with k | _ | _ <;> rfl
    rw [hf, List.append_nil] at h1
    rw [List.length_reverse] at h2
    replace h2 := h2.trans (congrArg some h4)
    rw [iterate_add_apply, iterate_add_apply]
    refine (congrArg (fun z => (flip bind (skipTM M.tm M.inputAlphabet R).step)^[(M.outputsFun x.1).steps]
      ((flip bind (skipTM M.tm M.inputAlphabet R).step)^[(ea x.1).length + 1]
        ((flip bind (skipTM M.tm M.inputAlphabet R).step)^[i.length + 1] (some z)))) h0).trans ?_
    refine (congrArg (fun z => (flip bind (skipTM M.tm M.inputAlphabet R).step)^[(M.outputsFun x.1).steps]
      ((flip bind (skipTM M.tm M.inputAlphabet R).step)^[(ea x.1).length + 1] z)) h1).trans ?_
    refine (congrArg (fun z => (flip bind (skipTM M.tm M.inputAlphabet R).step)^[(M.outputsFun x.1).steps] z) h2).trans ?_
    refine h3.trans ?_
    refine (congrArg (Option.map (inside M.tm)) (M.outputsFun x.1).evals_in_steps).trans ?_
    exact congrArg some h5
  · have h1 := (M.outputsFun x.1).steps_le_m
    have h2 := eval_mono M.time (show (ea x.1).length ≤ ((ea x.1).map Sum.inl ++ x.2.map (Sum.inr (α := αΓ))).length by simp)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    simp only [List.length_append, List.length_map] at h1 h2 ⊢
    omega
  · rcases k with k | _ | _
    · exact hM k
    · exact inferInstanceAs (Finite (αΓ ⊕ R))
    · exact inferInstanceAs (Finite αΓ)

end Ignore

end BigOSpeedrun.MetricTSP.Tools
