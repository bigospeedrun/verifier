module

public import Submission.M10
public import Submission.M119
public import Submission.M128
public import Submission.M129
public import Submission.M131
public import Submission.M134
public import Submission.M135
public import Submission.M139
public import Submission.M143
public import Submission.M145
public meta import Submission.M3
public import Submission.M35
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: keys and block products as expressions (`ModSr2LayNestedKindRamPeKy`)

Prefix `sr2lnkreky`.

* `sr2lnkrekyE rs ds`: Horner encoding with constant radices `rs` of digit expressions `ds`;
  **`Sr2lnkrexG.ky`**: value `sr2lnkrtbEnc rs vs` (`sr2lnkrtbKey` is such an encoding).
* `sr2lnkrekyBP ℓ Λ b`: the product over the real blocks `s < t, g < G, c < ks g` (`ks g` read
  from the param block, as in `Sr2lnkrexrH`) of the body `b`, which sees `s, g, ks g, c` at
  levels `ℓ … ℓ + 3`. **`sr2lnkreky_blocks_prod`** (math): the product over
  `sr2lnkecBlocks` is this nested product. **`Sr2lnkrexG.bp`**: value, safety and time.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Math -/

theorem sr2lnkreky_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B k : ℕ}
    (h : ∀ i ∈ s, f i ≤ B ^ k) : ∏ i ∈ s, f i ≤ B ^ (k * s.card) := by
  rw [pow_mul]; exact Finset.prod_le_pow_card s f _ h


theorem sr2lnkreky_range_prod (h : ℕ → ℕ) :
    ∀ n, ((List.range n).map h).prod = ∏ i ∈ range n, h i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, sr2lnkreky_range_prod h n,
      prod_range_succ]
    simp

theorem sr2lnkreky_flat_prod {α : Type*} (F : ℕ → List α) (f : α → ℕ) :
    ∀ n, (((List.range n).flatMap F).map f).prod = ∏ i ∈ range n, ((F i).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.prod_append,
      sr2lnkreky_flat_prod F f n, prod_range_succ]
    simp

/-- The product over the real blocks is the nested product. -/
theorem sr2lnkreky_blocks_prod {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (f : ℕ × ℕ × ℕ → ℕ) :
    ((sr2lnkecBlocks Γ t).map f).prod =
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range (Γ.ks g), f (s, g, c) := by
  unfold sr2lnkecBlocks
  rw [sr2lnkreky_flat_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [sr2lnkreky_flat_prod]
  refine prod_congr rfl fun g _ => ?_
  rw [List.map_map]
  exact sr2lnkreky_range_prod _ _

/-! ## 2. The expressions -/

/-- **Horner encoding** with constant radices `rs` of the digit expressions `ds`. -/
def sr2lnkrekyE : List ℕ → List Sr2lnkrexE → Sr2lnkrexE
  | r :: rs, d :: ds => add d (mul (c r) (sr2lnkrekyE rs ds))
  | _, _ => c 0

/-- **The product over the real blocks** of `b` (environment length `ℓ`; `b` sees `s, g, ks g, c`
at levels `ℓ … ℓ + 3`). -/
def sr2lnkrekyBP (ℓ : ℕ) (Λ : Sr2lnkrexrL) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  red .prod (v Λ.lt) (c 1)
    (red .prod (c Λ.G) (c 1)
      (lett (ld (add (v Λ.lP) (add (c Λ.kOff) (v (ℓ + 1)))))
        (red .prod (v (ℓ + 2)) (c 1) b)))

/-- The time of a block product. -/
def sr2lnkrekyTB (t G Kc tb : ℕ) : ℕ := 55 + t * (G * (Kc * (tb + 50) + 215) + 100)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **Horner encoding.** -/
theorem ky {tb : ℕ} : ∀ {ds : List Sr2lnkrexE} {vs rs : List ℕ},
    List.Forall₂ (fun d x => Sr2lnkrexG W S PB D ν d env x tb) ds vs →
    List.Forall₂ (· < ·) vs rs → ((rs.prod : ℕ) : ℤ) ≤ W →
    Sr2lnkrexG W S PB D ν (sr2lnkrekyE rs ds) env (sr2lnkrtbEnc rs vs)
      (rs.length * (tb + 50) + 10)
  | _, _, _, .nil, .nil, hW => by
    simp only [List.prod_nil, Nat.cast_one] at hW
    simp only [sr2lnkrekyE, sr2lnkrtbEnc, List.length_nil, zero_mul, zero_add]
    exact c (by omega)
  | _, _, _, @List.Forall₂.cons _ _ _ d x ds vs hd h1,
      @List.Forall₂.cons _ _ _ _ r _ rs hxr h2, hW => by
    have hlt := sr2lnkrtb_enc_lt rs vs h2
    rw [List.prod_cons] at hW
    have hr1 : 1 ≤ r := by omega
    have hp : 1 ≤ rs.prod := by omega
    have hW' : ((rs.prod : ℕ) : ℤ) ≤ W :=
      le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hr1) hW
    have ih := ky h1 h2 hW'
    have hrW : ((r : ℕ) : ℤ) ≤ W :=
      le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ hp) hW
    have hm1 : r * sr2lnkrtbEnc rs vs ≤ r * rs.prod := Nat.mul_le_mul_left _ hlt.le
    have hm2 : x + r * sr2lnkrtbEnc rs vs ≤ r * rs.prod := by
      have : r * (sr2lnkrtbEnc rs vs + 1) ≤ r * rs.prod := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_add, mul_one] at this; omega
    have hm := mul (c hrW) ih (le_trans (by exact_mod_cast hm1) hW)
    have ha := add hd hm (le_trans (by exact_mod_cast hm2) hW)
    show Sr2lnkrexG W S PB D ν (.add d (.mul (.c r) (sr2lnkrekyE rs ds))) env
      (x + r * sr2lnkrtbEnc rs vs) ((r :: rs).length * (tb + 50) + 10)
    refine ha.mono ?_
    rw [List.length_cons, Nat.add_mul, one_mul]
    omega

theorem sr2lnkreky_pprod {f : ℕ → ℕ} {B k m M : ℕ} (hB : 1 ≤ B) (hf : ∀ i < m, f i ≤ B ^ k)
    (hM : k * m ≤ M) : ∀ j ≤ m, ∏ i ∈ range j, f i ≤ B ^ M := by
  intro j hj
  refine le_trans (sr2lnkreky_prod_le (range j) f (k := k) fun i hi => hf i (by
    have := mem_range.1 hi; omega)) (Nat.pow_le_pow_right hB ?_)
  rw [card_range]
  exact le_trans (Nat.mul_le_mul_left _ hj) hM

set_option maxHeartbeats 4000000 in
/-- **A product over the real blocks.** -/
theorem bp {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ) {b : Sr2lnkrexE}
    {f : ℕ → ℕ → ℕ → ℕ} {B tb : ℕ} (hB : 1 ≤ B)
    (hb : ∀ s < t, ∀ g < Λ.G, ∀ c < ks g,
      Sr2lnkrexG W S PB D ν b (env ++ [s, g, ks g, c]) (f s g c) tb)
    (hf : ∀ s < t, ∀ g < Λ.G, ∀ c < ks g, f s g c ≤ B)
    (hW : ((B ^ (t * Λ.G * Kc) + t + Λ.G + Kc + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrekyBP ℓ Λ b) env
      (∏ s ∈ range t, ∏ g ∈ range Λ.G, ∏ c ∈ range (ks g), f s g c)
      (sr2lnkrekyTB t Λ.G Kc tb) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ B ^ (t * Λ.G * Kc) + t + Λ.G + Kc + 2 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hSW := H.SW
  have hlP := H.lP
  have gt : Sr2lnkrexG W S PB D ν (.v Λ.lt) env t 15 :=
    vat H.lt H.vt (hWn _ (by omega))
  have T2 : ∀ g < Λ.G, ks g * (tb + 50) ≤ Kc * (tb + 50) := fun g hg =>
    Nat.mul_le_mul_right _ (H.ksle g hg)
  -- the inner product over `c`
  have hin : ∀ s < t, ∀ g < Λ.G,
      Sr2lnkrexG W S PB D ν (.lett (.ld (.add (.v Λ.lP) (.add (.c Λ.kOff) (.v (env.length + 1)))))
        (.red .prod (.v (env.length + 2)) (.c 1) b)) (env ++ [s] ++ [g])
        (∏ c ∈ range (ks g), f s g c) (Kc * (tb + 50) + 165) := by
    intro s hs g hg
    have hK : Kc ≤ t * Λ.G * Kc := by
      have : 1 ≤ t * Λ.G := Nat.one_le_iff_ne_zero.2 (by
        have := Nat.mul_pos (show 0 < t by omega) (show 0 < Λ.G by omega); omega)
      calc Kc = 1 * Kc := (one_mul _).symm
        _ ≤ t * Λ.G * Kc := Nat.mul_le_mul_right _ this
    have hBK : B ^ Kc ≤ B ^ (t * Λ.G * Kc) := Nat.pow_le_pow_right hB hK
    set e2 := env ++ [s] ++ [g] with he2
    have l2 : e2.length = env.length + 2 := by simp [he2]
    have gP : Sr2lnkrexG W S PB D ν (.v Λ.lP) e2 P 15 :=
      vat (by omega) (by rw [he2, List.append_assoc, sr2lnkrexm_getD_left _ H.lP, H.vP])
        (le_trans (by exact_mod_cast (show P ≤ S by have := H.kS; omega)) hSW)
    have gO : Sr2lnkrexG W S PB D ν (.c Λ.kOff) e2 Λ.kOff 10 :=
      c (le_trans (by exact_mod_cast (show Λ.kOff ≤ S by have := H.kS; omega)) hSW)
    have gg : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) e2 g 15 :=
      vat (by omega) (by rw [he2, sr2lnkrexr_getD_last _ _ _ (by simp)]) (hWn _ (by omega))
    have a1 := add gO gg (le_trans (by exact_mod_cast (show Λ.kOff + g ≤ S by
      have := H.kS; omega)) hSW)
    have a2 := add gP a1 (le_trans (by exact_mod_cast (show P + (Λ.kOff + g) ≤ S by
      have := H.kS; omega)) hSW)
    have gk := ldv a2 (by have := H.kS; omega) (Or.inr (by have := H.kB; omega)) (H.hks g hg)
      (hWn _ (by have := H.ksle g hg; omega))
    set e3 := e2 ++ [ks g] with he3
    have gkv : Sr2lnkrexG W S PB D ν (.v (env.length + 2)) e3 (ks g) 15 :=
      vat (by simp [he3, l2]) (by rw [he3, sr2lnkrexr_getD_last _ _ _ l2.symm])
        (hWn _ (by have := H.ksle g hg; omega))
    have hpr := prod (tb := tb) (fun c => f s g c) gkv
      (by have := hWn (ks g + 1) (by have := H.ksle g hg; omega); push_cast at this; omega)
      (fun c hc => by
        have e : e3 ++ [c] = env ++ [s, g, ks g, c] := by simp [he3, he2]
        rw [e]; exact hb s hs g hg c hc)
      (fun j hj => by
        have := sr2lnkreky_pprod (f := fun c => f s g c) (k := 1) (m := ks g)
          (M := t * Λ.G * Kc) hB (fun i hi => by rw [pow_one]; exact hf s hs g hg i hi)
          (by have := H.ksle g hg; omega) j hj
        exact hWn _ (by omega))
    refine (lett gk hpr).mono ?_
    have := T2 g hg
    omega
  -- the middle product over `g`
  have hmid : ∀ s < t,
      Sr2lnkrexG W S PB D ν (.red .prod (.c Λ.G) (.c 1)
        (.lett (.ld (.add (.v Λ.lP) (.add (.c Λ.kOff) (.v (env.length + 1)))))
          (.red .prod (.v (env.length + 2)) (.c 1) b))) (env ++ [s])
        (∏ g ∈ range Λ.G, ∏ c ∈ range (ks g), f s g c)
        (Λ.G * (Kc * (tb + 50) + 215) + 50) := by
    intro s hs
    have gG : Sr2lnkrexG W S PB D ν (.c Λ.G) (env ++ [s]) Λ.G 10 := c (hWn _ (by omega))
    have hpr := prod (tb := Kc * (tb + 50) + 165) (fun g => ∏ c ∈ range (ks g), f s g c) gG
      (by have := hWn (Λ.G + 1) (by omega); push_cast at this; omega)
      (fun g hg => hin s hs g hg)
      (fun j hj => by
        have := sr2lnkreky_pprod (f := fun g => ∏ c ∈ range (ks g), f s g c) (k := Kc)
          (m := Λ.G) (M := t * Λ.G * Kc) hB (fun g hg => by
            refine le_trans (sr2lnkreky_prod_le _ _ (B := B) (k := 1) fun c hc => by
              rw [pow_one]; exact hf s hs g hg c (mem_range.1 hc)) ?_
            rw [card_range, one_mul]; exact Nat.pow_le_pow_right hB (H.ksle g hg))
          (by
            have : Kc * Λ.G ≤ t * Λ.G * Kc := by
              rw [Nat.mul_comm Kc]; exact Nat.mul_le_mul_right _
                (Nat.le_mul_of_pos_left _ (by omega))
            exact this) j hj
        exact hWn _ (by omega))
    refine hpr.mono ?_
    have h1 : Λ.G * (Kc * (tb + 50) + 165 + 50) = Λ.G * (Kc * (tb + 50) + 215) := by ring_nf
    omega
  -- the outer product over `s`
  have hpr := prod (tb := Λ.G * (Kc * (tb + 50) + 215) + 50)
    (fun s => ∏ g ∈ range Λ.G, ∏ c ∈ range (ks g), f s g c) gt
    (by have := hWn (t + 1) (by omega); push_cast at this; omega)
    (fun s hs => hmid s hs)
    (fun j hj => by
      have := sr2lnkreky_pprod (f := fun s => ∏ g ∈ range Λ.G, ∏ c ∈ range (ks g), f s g c)
        (k := Λ.G * Kc) (m := t) (M := t * Λ.G * Kc) hB (fun s hs => by
          rw [show Λ.G * Kc = Kc * Λ.G from Nat.mul_comm _ _]
          refine le_trans (sr2lnkreky_prod_le _ _ (B := B) (k := Kc) fun g hg => ?_) ?_
          · refine le_trans (sr2lnkreky_prod_le _ _ (B := B) (k := 1) fun c hc => by
              rw [pow_one]; exact hf s hs g (mem_range.1 hg) c (mem_range.1 hc)) ?_
            rw [card_range, one_mul]
            exact Nat.pow_le_pow_right hB (H.ksle g (mem_range.1 hg))
          · rw [card_range])
        (by rw [Nat.mul_comm (Λ.G * Kc) t, Nat.mul_assoc]) j hj
      exact hWn _ (by omega))
  refine hpr.mono ?_
  unfold sr2lnkrekyTB
  have h1 : t * (Λ.G * (Kc * (tb + 50) + 215) + 50 + 50) =
      t * (Λ.G * (Kc * (tb + 50) + 215) + 100) := by ring_nf
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: the cell entries `Ei`, `Eo` as expressions (`ModSr2LayNestedKindRamPeCe`)

Prefix `sr2lnkrece`.

* `sr2lnkreceT3 H C1 C2 h`: a constant three-index table (`(x·C1 + y)·C2 + z`), rule
  **`Sr2lnkrexG.t3`**. Instances: `sr2lnkreceOinL` (Co's `Oin`), `sr2lnkreceOoutL` (PeO's `Oout`).
* `sr2lnkreceBx`: the flat block index `bIx s g c = (s G + g) Kc + c` (rule `bx`).
* **`Sr2lnkrexG.ei`**: the expression `sr2lnkreceEi` has value `sr2lnkreaEi Y t T np K OB rad p α
  pre κ j j' (s, g, c)` at a real block (all inputs at environment levels `Sr2lnkreceLv`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Constant tables -/

/-- A three-index constant table. -/
def sr2lnkreceT3 (H C1 C2 : ℕ) (h : ℕ → ℕ → ℕ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin (H * C1 * C2) => h (i.val / C2 / C1) (i.val / C2 % C1) (i.val % C2)

theorem sr2lnkrece_t3_len (H C1 C2 : ℕ) (h : ℕ → ℕ → ℕ → ℕ) :
    (sr2lnkreceT3 H C1 C2 h).length = H * C1 * C2 := List.length_ofFn

theorem sr2lnkrece_t3_ix {H C1 C2 x y z : ℕ} (hx : x < H) (hy : y < C1) (hz : z < C2) :
    (x * C1 + y) * C2 + z < H * C1 * C2 := by
  have h1 : x * C1 + y < H * C1 := by
    have : (x + 1) * C1 ≤ H * C1 := Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, one_mul] at this; omega
  have : (x * C1 + y + 1) * C2 ≤ H * C1 * C2 := Nat.mul_le_mul_right _ h1
  rw [Nat.add_mul, one_mul] at this; omega

theorem sr2lnkrece_t3_get {H C1 C2 : ℕ} (h : ℕ → ℕ → ℕ → ℕ) {x y z : ℕ} (hx : x < H)
    (hy : y < C1) (hz : z < C2) :
    (sr2lnkreceT3 H C1 C2 h).getD ((x * C1 + y) * C2 + z) 0 = h x y z := by
  have hlt := sr2lnkrece_t3_ix hx hy hz
  rw [List.getD_eq_getElem _ _ (by rw [sr2lnkrece_t3_len]; exact hlt)]
  simp only [sr2lnkreceT3, List.getElem_ofFn]
  obtain ⟨d1, m1⟩ := sr2lnkl_divmod (x := x * C1 + y) hz
  obtain ⟨d2, m2⟩ := sr2lnkl_divmod (x := x) hy
  rw [d1, m1, d2, m2]

theorem sr2lnkrece_t3_le {H C1 C2 : ℕ} {h : ℕ → ℕ → ℕ → ℕ} {B : ℕ}
    (hB : ∀ x < H, ∀ y < C1, ∀ z < C2, h x y z ≤ B) : ∀ v ∈ sr2lnkreceT3 H C1 C2 h, v ≤ B := by
  intro v hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  have hi := i.isLt
  have hC2 : 0 < C2 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
  have hC1 : 0 < C1 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi
  refine hB _ ?_ _ (Nat.mod_lt _ hC1) _ (Nat.mod_lt _ hC2)
  rw [Nat.div_lt_iff_lt_mul hC1, Nat.div_lt_iff_lt_mul hC2]; exact hi

section Tables

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)

/-- The inside `O` table (`CH` bounds the chunk fields). -/
def sr2lnkreceOinL (CH : ℕ) : List ℕ :=
  sr2lnkreceT3 (sr2lnklG ent) CH CH fun g a b => sr2lnkrcoOin (Γ := Γ) g a b

/-- The outside `O` table (`CH`, `CF` bound the chunk and family fields). -/
def sr2lnkreceOoutL (CH CF : ℕ) : List ℕ :=
  sr2lnkreceT3 (sr2lnklG ent) CH CF fun g a F => sr2lnkreoOout Y g a F

theorem sr2lnkrece_Oin_le (g a b : ℕ) : sr2lnkrcoOin (Γ := Γ) g a b ≤ Γ.oT g := by
  unfold sr2lnkrcoOin
  refine (card_le_card sdiff_subset).trans ?_
  rw [sr2lnkbr_tf_card (by omega)]

end Tables

/-! ## 2. Index expressions -/

/-- `(x · C1 + y) · C2 + z` for three index expressions. -/
def sr2lnkreceI3 (C1 C2 : ℕ) (xe ye ze : Sr2lnkrexE) : Sr2lnkrexE :=
  add (mul (add (mul xe (c C1)) ye) (c C2)) ze

/-- The flat block index `(s G + g) Kc + c` (levels `ls lg lK lc`). -/
def sr2lnkreceBx (G ls lg lK lc : ℕ) : Sr2lnkrexE :=
  add (mul (add (mul (v ls) (c G)) (v lg)) (v lK)) (v lc)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

theorem t3 {H C1 C2 : ℕ} {h : ℕ → ℕ → ℕ → ℕ} {xe ye ze : Sr2lnkrexE} {x y z tx ty tz : ℕ}
    (gx : Sr2lnkrexG W S PB D ν xe env x tx) (gy : Sr2lnkrexG W S PB D ν ye env y ty)
    (gz : Sr2lnkrexG W S PB D ν ze env z tz) (hx : x < H) (hy : y < C1) (hz : z < C2)
    {B : ℕ} (hB : ∀ x < H, ∀ y < C1, ∀ z < C2, h x y z ≤ B)
    (hW : ((H * C1 * C2 + B : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.tab (sr2lnkreceT3 H C1 C2 h) (sr2lnkreceI3 C1 C2 xe ye ze)) env
      (h x y z) (tx + ty + tz + 100 + 15 * (H * C1 * C2 + 1)) := by
  have hWn : ∀ a : ℕ, a ≤ H * C1 * C2 + B → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hlt := sr2lnkrece_t3_ix hx hy hz
  have h1 : x * C1 + y < H * C1 := by
    have : (x + 1) * C1 ≤ H * C1 := Nat.mul_le_mul_right _ hx
    rw [Nat.add_mul, one_mul] at this; omega
  have h2 : H * C1 ≤ H * C1 * C2 := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : H ≤ H * C1 := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : C1 ≤ H * C1 := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : C2 ≤ H * C1 * C2 := Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos (show 0 < H by omega) (show 0 < C1 by omega); omega)
  have gC1 : Sr2lnkrexG W S PB D ν (.c C1) env C1 10 := c (hWn _ (by omega))
  have gC2 : Sr2lnkrexG W S PB D ν (.c C2) env C2 10 := c (hWn _ (by omega))
  have m1 := mul gx gC1 (hWn _ (by omega))
  have a1 := add m1 gy (hWn _ (by omega))
  have m2 := mul a1 gC2 (hWn _ (by
    have : (x * C1 + y) * C2 ≤ H * C1 * C2 := Nat.mul_le_mul_right _ h1.le; omega))
  have a2 := add m2 gz (hWn _ (by omega))
  have ht := tab a2 (l := sr2lnkreceT3 H C1 C2 h)
    (fun v hv => hWn _ (by have := sr2lnkrece_t3_le hB v hv; omega))
    (by rw [sr2lnkrece_t3_len]; exact hWn _ (by omega))
  rw [sr2lnkrece_t3_get h hx hy hz, sr2lnkrece_t3_len] at ht
  exact ht.mono (by omega)

theorem bx {G ls lg lK lc s g Kc cc : ℕ} (h1 : ls < env.length) (h2 : lg < env.length)
    (h3 : lK < env.length) (h4 : lc < env.length) (v1 : env.getD ls 0 = s)
    (v2 : env.getD lg 0 = g) (v3 : env.getD lK 0 = Kc) (v4 : env.getD lc 0 = cc)
    {t : ℕ} (hs : s < t) (hg : g < G) (hc : cc < Kc) (hW : ((t * G * Kc + G : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceBx G ls lg lK lc) env ((s * G + g) * Kc + cc) 150 := by
  have hWn : ∀ a : ℕ, a ≤ t * G * Kc + G → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hlt := sr2lnkl_ix_lt (nk := 1) (q := 0) hs hg hc (by norm_num)
  unfold sr2lnklIx at hlt
  simp only [Nat.mul_one, Nat.add_zero] at hlt
  have e1 : s * G + g < t * G := by
    have : (s + 1) * G ≤ t * G := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, one_mul] at this; omega
  have e2 : (s * G + g) * Kc ≤ t * G * Kc := Nat.mul_le_mul_right _ e1.le
  have e3 : t * G ≤ t * G * Kc := Nat.le_mul_of_pos_right _ (by omega)
  have e4 : s * G ≤ t * G := Nat.mul_le_mul_right _ hs.le
  have e5 : Kc ≤ t * G * Kc := Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos (show 0 < t by omega) (show 0 < G by omega); omega)
  have e6 : t ≤ t * G := Nat.le_mul_of_pos_right _ (by omega)
  have gs : Sr2lnkrexG W S PB D ν (.v ls) env s 15 := vat h1 v1 (hWn _ (by omega))
  have gg : Sr2lnkrexG W S PB D ν (.v lg) env g 15 := vat h2 v2 (hWn _ (by omega))
  have gK : Sr2lnkrexG W S PB D ν (.v lK) env Kc 15 := vat h3 v3 (hWn _ (by omega))
  have gc : Sr2lnkrexG W S PB D ν (.v lc) env cc 15 := vat h4 v4 (hWn _ (by omega))
  have gG : Sr2lnkrexG W S PB D ν (.c G) env G 10 := c (hWn _ (by omega))
  have m1 := mul gs gG (hWn _ (by omega))
  have a1 := add m1 gg (hWn _ (by omega))
  have m2 := mul a1 gK (hWn _ (by omega))
  have a2 := add m2 gc (hWn _ (by omega))
  exact a2.mono (by omega)

end Sr2lnkrexG

/-! ## 3. The inside cell entry -/

/-- The environment levels of a cell. -/
structure Sr2lnkreceLv where
  /-- Family `κ`, individual `j`, partner (`j'` or `κ'`). -/
  lκ : ℕ
  lj : ℕ
  lj' : ℕ
  /-- Tag codes of `(κ, j)` and of the partner. -/
  lTj : ℕ
  lTj' : ℕ
  ls : ℕ
  lg : ℕ
  lc : ℕ
  lnT : ℕ
  lnF : ℕ
  lnB : ℕ
  lpl : ℕ
  lFR : ℕ
  lp : ℕ
  lα : ℕ

/-- The flat index of field `1` of the block. -/
def sr2lnkreceI1 (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) : Sr2lnkrexE :=
  add (mul (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) (c 2)) (c 1)

/-- The chunk field of `(κ, j)` (`j` at level `lj`). -/
def sr2lnkreceAf (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ lj : ℕ) :
    Sr2lnkrexE :=
  lett (sr2lnkreceI1 Λ V) (sr2lnkretxV FF FI Λ ℓ V.lκ lj)

/-- The `ι` descriptor of the code at level `lT`. -/
def sr2lnkreceDi (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ rad lT : ℕ) : Sr2lnkrexE :=
  sr2lnkreddE (add (mul (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) (v V.lnT)) (v lT)) ℓ V.lpl V.lFR rad

/-- The `φ` descriptor of the family at level `lk`. -/
def sr2lnkreceDp (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ rad lk : ℕ) : Sr2lnkrexE :=
  sr2lnkreddE (add (add (mul (v V.lnB) (v V.lnT))
    (mul (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) (v V.lnF))) (v lk)) ℓ V.lpl V.lFR rad

/-- The inside `O` digit. -/
def sr2lnkreceOi (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ CH : ℕ)
    (OinL : List ℕ) : Sr2lnkrexE :=
  tab OinL (sr2lnkreceI3 CH CH (v V.lg) (sr2lnkreceAf FF FI Λ V ℓ V.lj)
    (sr2lnkreceAf FF FI Λ V ℓ V.lj'))

/-- **The inside cell entry** (environment length `ℓ`). -/
def sr2lnkreceEi (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv)
    (ℓ CH np K G OB rad : ℕ) (T OinL : List ℕ) : Sr2lnkrexE :=
  tab T (sr2lnkrekyE (sr2lnkrtbRs np K G OB rad)
    [c 1, Sr2lnkrexE.eq (v V.lTj) (v V.lTj') (c 1) (c 0),
      sr2lnkreceDp Λ V ℓ rad V.lκ, sr2lnkreceDp Λ V ℓ rad V.lκ,
      sr2lnkreceDi Λ V ℓ rad V.lTj', sr2lnkreceDi Λ V ℓ rad V.lTj,
      sr2lnkreceOi FF FI Λ V ℓ CH OinL, c 0, v V.lg, v V.lα, v V.lp])

/-- The digit time of a cell. -/
def sr2lnkreceTD (Tv G CH : ℕ) : ℕ := 2 * Tv + 1000 + 15 * (G * CH * CH + 1)

/-- The time of a cell. -/
def sr2lnkreceTE (Tv G CH lT : ℕ) : ℕ := 11 * (sr2lnkreceTD Tv G CH + 50) + 10 + 15 * (lT + 1)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- The chunk field rule. -/
theorem caf {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {lj κ j s g cc X : ℕ} (lκ : V.lκ < ℓ) (hlj : lj < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD lj 0 = j)
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((t * Λ.G * Γ.Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceAf FF FI Λ V ℓ lj) env (sr2lnkreaAf Y t κ j (s, g, cc))
      (225 + sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X) := by
  subst hℓ
  have hG := HF.G
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Γ.Kc * 2 + Λ.G + 4 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hbIlt : (s * Λ.G + g) * Γ.Kc + cc < t * Λ.G * Γ.Kc := by
    have := sr2lnkl_ix_lt (nk := 1) (q := 0) hs (show g < Λ.G by omega) hKc (by norm_num)
    unfold sr2lnklIx at this; simpa using this
  have hK1 : Λ.G ≤ t * Λ.G * Γ.Kc := by
    have := Nat.mul_pos (Nat.zero_lt_of_lt hs) (Nat.zero_lt_of_lt hKc)
    calc Λ.G = 1 * Λ.G * 1 := by ring
      _ ≤ t * Λ.G * Γ.Kc := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have gbx : Sr2lnkrexG W S PB D ν (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) env
      ((s * Λ.G + g) * Γ.Kc + cc) 150 :=
    bx (t := t) ls lg H.lK lc vs vg H.vK vc hs (by omega) hKc (hWn _ (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn _ (by omega))
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) env 1 10 := c (hWn _ (by omega))
  have gi1 : Sr2lnkrexG W S PB D ν (sr2lnkreceI1 Λ V) env
      (((s * Λ.G + g) * Γ.Kc + cc) * 2 + 1) 210 :=
    (add (mul gbx g2 (hWn _ (by omega))) g1 (hWn _ (by omega))).mono (by omega)
  have hi1 : ((s * Λ.G + g) * Γ.Kc + cc) * 2 + 1 < t * Λ.G * Γ.Kc * 2 := by omega
  have hix : sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g cc 1 = ((s * Λ.G + g) * Γ.Kc + cc) * 2 + 1 := by
    unfold sr2lnklIx; rw [hG]
  have afj := af HF H rfl gi1 lκ hlj vκ vj hi1 hκX hjX hWv
  rw [← hix, ← sr2lnkretx_af Y t hZ hs hg hc (by norm_num) κ j] at afj
  exact afj.mono (by omega)

/-- The `ι` descriptor rule. -/
theorem cdi {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hG : Λ.G = sr2lnklG ent) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {lT x s g cc FR rad : ℕ} {pre : List ℕ} (hlT : lT < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ) (lnT : V.lnT < ℓ) (lpl : V.lpl < ℓ)
    (lFR : V.lFR < ℓ) (vx : env.getD lT 0 = x)
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (hx : x < Y.nTag t)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hpre : ∀ x ∈ pre, (x : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * Y.nTag t + t * Λ.G * Γ.Kc + Λ.G + FR + pre.length + rad : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceDi Λ V ℓ rad lT) env
      (sr2lnkrcmD rad pre (sr2lnkreaI Y t x (s, g, cc))) 350 := by
  subst hℓ
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hWn : ∀ a : ℕ, a ≤ Y.nBlk t * Y.nTag t + t * Λ.G * Γ.Kc + Λ.G + FR + pre.length + rad →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hnB : Y.nBlk t = t * Λ.G * Γ.Kc := by rw [hG]; rfl
  have hbIlt : (s * Λ.G + g) * Γ.Kc + cc < Y.nBlk t := by
    rw [hnB]
    have := sr2lnkl_ix_lt (nk := 1) (q := 0) hs (show g < Λ.G by omega) hKc (by norm_num)
    unfold sr2lnklIx at this; simpa using this
  have hbT : ((s * Λ.G + g) * Γ.Kc + cc) * Y.nTag t + x < Y.nBlk t * Y.nTag t := by
    have : (((s * Λ.G + g) * Γ.Kc + cc) + 1) * Y.nTag t ≤ Y.nBlk t * Y.nTag t :=
      Nat.mul_le_mul_right _ hbIlt
    rw [Nat.add_mul, one_mul] at this; omega
  have gbx : Sr2lnkrexG W S PB D ν (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) env
      ((s * Λ.G + g) * Γ.Kc + cc) 150 :=
    bx (t := t) ls lg H.lK lc vs vg H.vK vc hs (by omega) hKc (hWn _ (by rw [← hnB]; omega))
  have gnT : Sr2lnkrexG W S PB D ν (.v V.lnT) env (Y.nTag t) 15 := vat lnT vnT (hWn _ (by
    have : Y.nTag t ≤ Y.nBlk t * Y.nTag t := Nat.le_mul_of_pos_left _ (by omega)
    omega))
  have gx : Sr2lnkrexG W S PB D ν (.v lT) env x 15 := vat hlT vx (hWn _ (by omega))
  have gi := add (mul gbx gnT (hWn _ (by omega))) gx (hWn _ (by omega))
  have hd := dsc gi rfl lpl lFR vpl vFR hdig hFB hFS hpre (hWn _ (by omega)) (rad := rad)
  have hI : sr2lnkreaI Y t x (s, g, cc) = ((s * Λ.G + g) * Γ.Kc + cc) * Y.nTag t + x := by
    unfold sr2lnkreaI Sr2lnkdSplit.bIx; rw [hG]
  rw [hI]
  exact hd.mono (by omega)

/-- The `φ` descriptor rule. -/
theorem cdp {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hG : Λ.G = sr2lnklG ent) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {lk κ s g cc FR rad : ℕ} {pre : List ℕ} (hlk : lk < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ) (lnT : V.lnT < ℓ) (lnF : V.lnF < ℓ)
    (lnB : V.lnB < ℓ) (lpl : V.lpl < ℓ) (lFR : V.lFR < ℓ) (vκ : env.getD lk 0 = κ)
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vnF : env.getD V.lnF 0 = Y.nFam t)
    (vnB : env.getD V.lnB 0 = Y.nBlk t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (hκ : κ < Y.nFam t)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hpre : ∀ x ∈ pre, (x : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc + Λ.G + FR + pre.length + rad :
      ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceDp Λ V ℓ rad lk) env
      (sr2lnkrcmD rad pre (sr2lnkreaP Y t κ (s, g, cc))) 420 := by
  subst hℓ
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  set M := Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc + Λ.G + FR + pre.length + rad
    with hM
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hnB : Y.nBlk t = t * Λ.G * Γ.Kc := by rw [hG]; rfl
  have hbIlt : (s * Λ.G + g) * Γ.Kc + cc < Y.nBlk t := by
    rw [hnB]
    have := sr2lnkl_ix_lt (nk := 1) (q := 0) hs (show g < Λ.G by omega) hKc (by norm_num)
    unfold sr2lnklIx at this; simpa using this
  have hsplit : Y.nBlk t * (Y.nTag t + Y.nFam t) = Y.nBlk t * Y.nTag t + Y.nBlk t * Y.nFam t :=
    Nat.mul_add _ _ _
  have hbF : ((s * Λ.G + g) * Γ.Kc + cc) * Y.nFam t + κ < Y.nBlk t * Y.nFam t := by
    have : (((s * Λ.G + g) * Γ.Kc + cc) + 1) * Y.nFam t ≤ Y.nBlk t * Y.nFam t :=
      Nat.mul_le_mul_right _ hbIlt
    rw [Nat.add_mul, one_mul] at this; omega
  have hTle : Y.nTag t ≤ Y.nBlk t * Y.nTag t := Nat.le_mul_of_pos_left _ (by omega)
  have hFle : Y.nFam t ≤ Y.nBlk t * Y.nFam t := Nat.le_mul_of_pos_left _ (by omega)
  have hBle : Y.nBlk t ≤ Y.nBlk t * Y.nFam t := Nat.le_mul_of_pos_right _ (by omega)
  have gbx : Sr2lnkrexG W S PB D ν (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) env
      ((s * Λ.G + g) * Γ.Kc + cc) 150 :=
    bx (t := t) ls lg H.lK lc vs vg H.vK vc hs (by omega) hKc (hWn _ (by rw [← hnB]; omega))
  have gnT : Sr2lnkrexG W S PB D ν (.v V.lnT) env (Y.nTag t) 15 := vat lnT vnT (hWn _ (by omega))
  have gnF : Sr2lnkrexG W S PB D ν (.v V.lnF) env (Y.nFam t) 15 := vat lnF vnF (hWn _ (by omega))
  have gnB : Sr2lnkrexG W S PB D ν (.v V.lnB) env (Y.nBlk t) 15 := vat lnB vnB (hWn _ (by omega))
  have gκ : Sr2lnkrexG W S PB D ν (.v lk) env κ 15 := vat hlk vκ (hWn _ (by omega))
  have gi := add (add (mul gnB gnT (hWn _ (by omega))) (mul gbx gnF (hWn _ (by omega)))
    (hWn _ (by omega))) gκ (hWn _ (by omega))
  have hd := dsc gi rfl lpl lFR vpl vFR hdig hFB hFS hpre (hWn _ (by omega)) (rad := rad)
  have hI : sr2lnkreaP Y t κ (s, g, cc) =
      Y.nBlk t * Y.nTag t + ((s * Λ.G + g) * Γ.Kc + cc) * Y.nFam t + κ := by
    unfold sr2lnkreaP Sr2lnkdSplit.bIx; rw [hG]
  rw [hI]
  exact hd.mono (by omega)

/-- The descriptor digits are at most `rad`. -/
theorem sr2lnkrece_D_le {rad : ℕ} {pre : List ℕ} (hv : ∀ x ∈ pre, x < rad) (i : ℕ) :
    sr2lnkrcmD rad pre i ≤ rad := by
  unfold sr2lnkrcmD; split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]; exact (hv _ (List.getElem_mem h)).le
  · exact le_rfl

/-- **A cell from its eleven digits.** -/
theorem ck {np K G OB rad tb : ℕ} {T : List ℕ} {es : List Sr2lnkrexE}
    {d1 d2 v3 v2 v1 v0 O d8 g α p : ℕ}
    (h : List.Forall₂ (fun e d => Sr2lnkrexG W S PB D ν e env d tb) es
      [d1, d2, v3, v2, v1, v0, O, d8, g, α, p])
    (h1 : d1 < 2) (h2 : d2 < 2) (h3 : v3 ≤ rad) (h4 : v2 ≤ rad) (h5 : v1 ≤ rad) (h6 : v0 ≤ rad)
    (h7 : O ≤ OB) (h8 : d8 < 2) (h9 : g < G) (h10 : α < K) (h11 : p < np)
    (hWk : (((sr2lnkrtbRs np K G OB rad).prod : ℕ) : ℤ) ≤ W)
    (hWT : ∀ y ∈ T, (y : ℤ) ≤ W) (hWTl : (T.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (.tab T (sr2lnkrekyE (sr2lnkrtbRs np K G OB rad) es)) env
      (T.getD (sr2lnkrtbEnc (sr2lnkrtbRs np K G OB rad) [d1, d2, v3, v2, v1, v0, O, d8, g, α, p])
        0) (11 * (tb + 50) + 10 + 15 * (T.length + 1)) := by
  have hk := ky h (rs := sr2lnkrtbRs np K G OB rad) (by
      unfold sr2lnkrtbRs
      simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
      exact ⟨h1, h2, by omega, by omega, by omega, by omega, by omega, h8, h9, h10, h11⟩) hWk
  exact tab hk hWT hWTl

/-- The inside `O` digit rule. -/
theorem coi {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j j' s g cc X CH OB : ℕ} (lκ : V.lκ < ℓ) (lj : V.lj < ℓ)
    (lj' : V.lj' < ℓ) (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = j')
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hj'X : j' ≤ X)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((t * Λ.G * Γ.Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CH + OB : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceOi FF FI Λ V ℓ CH (sr2lnkreceOinL (Γ := Γ) CH)) env
      (sr2lnkrcoOin (Γ := Γ) g (sr2lnkreaAf Y t κ j (s, g, cc)) (sr2lnkreaAf Y t κ j' (s, g, cc)))
      (2 * sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X + 565 +
        15 * (sr2lnklG ent * CH * CH + 1)) := by
  have hG := HF.G
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hAf : ∀ x, Γ.af t x s g cc 1 < CH := fun x => by
    have h1 := sr2lnkl_fld_lt hrA hs hg hKc (show 1 < 5 by norm_num) x
    have h2 : Γ.rA g cc 1 = 2 ^ Γ.ch g := by
      unfold Sr2lnklGeo.rA sr2lnklR Sr2lnklGeo.wA; simp [hc]
    have := hCH g hg
    unfold Sr2lnklGeo.af; omega
  have a1 := caf hZ HF H hℓ V lκ lj ls lg lc vκ vj vs vg vc hs hg hc hκX hjX hWv hWd
  have a2 := caf hZ HF H hℓ V lκ lj' ls lg lc vκ vj' vs vg vc hs hg hc hκX hj'X hWv hWd
  have gg : Sr2lnkrexG W S PB D ν (.v V.lg) env g 15 :=
    vat (by omega) vg (le_trans (by exact_mod_cast (show g ≤ t * Λ.G * Γ.Kc * 2 + Λ.G + 4 by
      omega)) hWd)
  have gO := t3 (h := fun g a b => sr2lnkrcoOin (Γ := Γ) g a b) (H := sr2lnklG ent) (C1 := CH)
    (C2 := CH) gg a1 a2 hg (hAf _) (hAf _) (B := OB)
    (fun g' hg' _ _ _ _ => (sr2lnkrece_Oin_le g' _ _).trans (hOB g' hg')) hWO
  exact gO.mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The inside cell entry** `Ei κ j j' (s, g, c)` at a real block. -/
theorem ei {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j j' s g cc pp α X CH np K OB rad FR : ℕ} {pre T : List ℕ}
    (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ) (lTj' : V.lTj' < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ) (lnT : V.lnT < ℓ) (lnF : V.lnF < ℓ)
    (lnB : V.lnB < ℓ) (lpl : V.lpl < ℓ) (lFR : V.lFR < ℓ) (lp : V.lp < ℓ) (lα : V.lα < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = j')
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vTj' : env.getD V.lTj' 0 = sr2lnkreaTix Y t κ j')
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vnF : env.getD V.lnF 0 = Y.nFam t)
    (vnB : env.getD V.lnB 0 = Y.nBlk t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (vp : env.getD V.lp 0 = pp) (vα : env.getD V.lα 0 = α)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκ : κ < Y.nFam t)
    (hκX : κ ≤ X) (hjX : j ≤ X) (hj'X : j' ≤ X) (hp : pp < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hv : ∀ x ∈ pre, x < rad)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W)
    (hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CH + OB : ℕ) : ℤ) ≤ W)
    (hWT : ∀ y ∈ T, (y : ℤ) ≤ W) (hWTl : (T.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceEi FF FI Λ V ℓ CH np K (sr2lnklG ent) OB rad T
        (sr2lnkreceOinL (Γ := Γ) CH)) env
      (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j' (s, g, cc))
      (sr2lnkreceTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X) (sr2lnklG ent) CH T.length) := by
  have hG := HF.G
  set M := Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 with hM
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hTj := sr2lnkec_tagIx_lt Y t (sr2lnktMk Y t κ j)
  have hTj' := sr2lnkec_tagIx_lt Y t (sr2lnktMk Y t κ j')
  have hsplit : Y.nBlk t * (Y.nTag t + Y.nFam t) = Y.nBlk t * Y.nTag t + Y.nBlk t * Y.nFam t :=
    Nat.mul_add _ _ _
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hnB : Y.nBlk t = t * Λ.G * Γ.Kc := by rw [hG]; rfl
  have hB1 : 1 ≤ Y.nBlk t := by
    rw [hnB]; exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt hs) (by omega))
      (Nat.zero_lt_of_lt hKc)
  have hTle : Y.nTag t ≤ Y.nBlk t * Y.nTag t := Nat.le_mul_of_pos_left _ (by omega)
  have hpreW : ∀ x ∈ pre, (x : ℤ) ≤ W := fun x hx => hWn _ (by have := hv x hx; omega)
  have gι := cdi hG H hℓ V lTj ls lg lc lnT lpl lFR vTj vs vg vc vnT vpl vFR
    (by unfold sr2lnkreaTix; exact hTj) hs hg hc hdig hFB hFS hpreW (rad := rad)
    (hWn _ (by omega))
  have gι' := cdi hG H hℓ V lTj' ls lg lc lnT lpl lFR vTj' vs vg vc vnT vpl vFR
    (by unfold sr2lnkreaTix; exact hTj') hs hg hc hdig hFB hFS hpreW (rad := rad)
    (hWn _ (by omega))
  have gφ := cdp hG H hℓ V lκ ls lg lc lnT lnF lnB lpl lFR vκ vs vg vc vnT vnF vnB vpl vFR hκ hs
    hg hc hdig hFB hFS hpreW (rad := rad) (hWn _ (by omega))
  have gO := coi hZ HF H hℓ V lκ lj lj' ls lg lc vκ vj vj' vs vg vc hs hg hc hκX hjX hj'X hOB hCH
    hWv (hWn _ (by omega)) hWO
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) env 1 10 := c (hWn _ (by omega))
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) env 0 10 := c (hWn _ (by omega))
  have gTj : Sr2lnkrexG W S PB D ν (.v V.lTj) env (sr2lnkreaTix Y t κ j) 15 :=
    vat (hℓ ▸ lTj) vTj (hWn _ (by unfold sr2lnkreaTix; omega))
  have gTj' : Sr2lnkrexG W S PB D ν (.v V.lTj') env (sr2lnkreaTix Y t κ j') 15 :=
    vat (hℓ ▸ lTj') vTj' (hWn _ (by unfold sr2lnkreaTix; omega))
  have ge := eq (p := .c 1) (q := .c 0) gTj gTj' (fun _ => g1) (fun _ => g0)
  have hbe : (if sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ j' then 1 else 0) =
      (if decide (sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ j') = true then 1 else 0) := by simp
  rw [hbe] at ge
  have gg : Sr2lnkrexG W S PB D ν (.v V.lg) env g 15 := vat (hℓ ▸ lg) vg (hWn _ (by omega))
  have gα : Sr2lnkrexG W S PB D ν (.v V.lα) env α 15 := vat (hℓ ▸ lα) vα (hWn _ (by omega))
  have gp : Sr2lnkrexG W S PB D ν (.v V.lp) env pp 15 := vat (hℓ ▸ lp) vp (hWn _ (by omega))
  set Tv := sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
    (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X with hTv
  set TD := sr2lnkreceTD Tv (sr2lnklG ent) CH with hTD
  have hTD : 2 * Tv + 1000 ≤ TD ∧
      2 * Tv + 565 + 15 * (sr2lnklG ent * CH * CH + 1) ≤ TD := by
    rw [hTD]; unfold sr2lnkreceTD; omega
  obtain ⟨hT1, hT2⟩ := hTD
  have h1 : (if true = true then 1 else 0 : ℕ) = 1 := rfl
  have hk := ck (tb := TD) (T := T) (np := np) (K := K) (G := sr2lnklG ent) (OB := OB) (rad := rad)
    (.cons (h1 ▸ g1.mono (by omega)) (.cons (ge.mono (by omega)) (.cons (gφ.mono (by omega))
    (.cons (gφ.mono (by omega)) (.cons (gι'.mono (by omega)) (.cons (gι.mono (by omega))
    (.cons (gO.mono hT2) (.cons (g0.mono (by omega)) (.cons (gg.mono (by omega))
    (.cons (gα.mono (by omega)) (.cons (gp.mono (by omega)) .nil)))))))))))
    (by decide) (by split_ifs <;> omega) (sr2lnkrece_D_le hv _) (sr2lnkrece_D_le hv _)
    (sr2lnkrece_D_le hv _) (sr2lnkrece_D_le hv _)
    ((sr2lnkrece_Oin_le g _ _).trans (hOB g hg)) (by norm_num) hg hα hp hWk hWT hWTl
  exact hk

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: the outside cell entry `Eo` as an expression (`ModSr2LayNestedKindRamPeCx`)

Prefix `sr2lnkrecx`. The outside companion of `ModSr2LayNestedKindRamPeCe`:

* `sr2lnkrecxF`: the family chunk field `F κ' (s, g, c)` (via `fk`), rule **`Sr2lnkrexG.cfx`**.
* `sr2lnkrecxOo`: the outside `O` digit `Oout g (Af κ j) (F κ')`, rule **`Sr2lnkrexG.coo`**.
* **`Sr2lnkrexG.eo`**: `sr2lnkrecxEo` has value `sr2lnkreaEo … κ j κ' (s, g, c)`. The partner
  family `κ'` sits at level `V.lj'`, the tag code of `mk κ' 0` at `V.lTj'`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The family chunk field of the partner family at level `V.lj'`. -/
def sr2lnkrecxF (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkrexrDigL FF Λ ℓ (.v V.lj') (sr2lnkreceI1 Λ V)

/-- The outside `O` digit. -/
def sr2lnkrecxOo (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ CH CF : ℕ)
    (OoutL : List ℕ) : Sr2lnkrexE :=
  tab OoutL (sr2lnkreceI3 CH CF (v V.lg) (sr2lnkreceAf FF FI Λ V ℓ V.lj) (sr2lnkrecxF FF Λ V ℓ))

/-- **The outside cell entry** (environment length `ℓ`). -/
def sr2lnkrecxEo (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv)
    (ℓ CH CF np K G OB rad : ℕ) (T OoutL : List ℕ) : Sr2lnkrexE :=
  tab T (sr2lnkrekyE (sr2lnkrtbRs np K G OB rad)
    [c 0, Sr2lnkrexE.eq (v V.lTj) (v V.lTj') (c 1) (c 0),
      sr2lnkreceDp Λ V ℓ rad V.lj', sr2lnkreceDp Λ V ℓ rad V.lκ,
      sr2lnkreceDi Λ V ℓ rad V.lTj', sr2lnkreceDi Λ V ℓ rad V.lTj,
      sr2lnkrecxOo FF FI Λ V ℓ CH CF OoutL, c 1, v V.lg, v V.lα, v V.lp])

/-- The digit time of an outside cell. -/
def sr2lnkrecxTD (Tv TL G CH CF : ℕ) : ℕ := Tv + TL + 1500 + 15 * (G * CH * CF + 1)

/-- The time of an outside cell. -/
def sr2lnkrecxTE (Tv TL G CH CF lT : ℕ) : ℕ :=
  11 * (sr2lnkrecxTD Tv TL G CH CF + 50) + 10 + 15 * (lT + 1)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The field-`1` index of a block. -/
theorem ci1 {env : List ℕ} {Λ : Sr2lnkrexrL} (V : Sr2lnkreceLv) {s g cc t Kc : ℕ}
    (hlK : Λ.lK < env.length) (vK : env.getD Λ.lK 0 = Kc)
    (ls : V.ls < env.length) (lg : V.lg < env.length) (lc : V.lc < env.length)
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (hs : s < t) (hg : g < Λ.G) (hc : cc < Kc)
    (hWd : ((t * Λ.G * Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreceI1 Λ V) env (((s * Λ.G + g) * Kc + cc) * 2 + 1) 210 ∧
      ((s * Λ.G + g) * Kc + cc) * 2 + 1 < t * Λ.G * Kc * 2 := by
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Kc * 2 + Λ.G + 4 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hbIlt : (s * Λ.G + g) * Kc + cc < t * Λ.G * Kc := by
    have := sr2lnkl_ix_lt (nk := 1) (q := 0) hs hg hc (by norm_num)
    unfold sr2lnklIx at this; simpa using this
  have hK1 : Λ.G ≤ t * Λ.G * Kc := by
    have := Nat.mul_pos (Nat.zero_lt_of_lt hs) (Nat.zero_lt_of_lt hc)
    calc Λ.G = 1 * Λ.G * 1 := by ring
      _ ≤ t * Λ.G * Kc := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have gbx : Sr2lnkrexG W S PB D ν (sr2lnkreceBx Λ.G V.ls V.lg Λ.lK V.lc) env
      ((s * Λ.G + g) * Kc + cc) 150 :=
    bx (t := t) ls lg hlK lc vs vg vK vc hs hg hc (hWn _ (by omega))
  have g2 : Sr2lnkrexG W S PB D ν (.c 2) env 2 10 := c (hWn _ (by omega))
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) env 1 10 := c (hWn _ (by omega))
  exact ⟨(add (mul gbx g2 (hWn _ (by omega))) g1 (hWn _ (by omega))).mono (by omega),
    by omega⟩

/-- The partner family chunk field rule. -/
theorem cfx {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ} {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ' s g cc X : ℕ} (lj' : V.lj' < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ)
    (vκ : env.getD V.lj' 0 = κ')
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκX : κ' ≤ X)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((t * Λ.G * Γ.Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrecxF FF Λ V ℓ) env (sr2lnkreoF Y t κ' s g cc)
      (225 + sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm) := by
  subst hℓ
  have hG := HF.G
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have H' := H.app [κ']
  have e1 : ∀ k < env.length, (env ++ [κ']).getD k 0 = env.getD k 0 :=
    fun k hk => sr2lnkrexm_getD_left _ hk
  have hl : (env ++ [κ']).length = env.length + 1 := by simp
  obtain ⟨gi, hi⟩ := ci1 (env := env ++ [κ']) (Λ := Λ) V (t := t) H'.lK H'.vK (by omega)
    (by omega) (by omega) (by rw [e1 _ ls, vs]) (by rw [e1 _ lg, vg]) (by rw [e1 _ lc, vc]) hs
    (by omega) hKc hWd
  have h := fk HF H rfl lj' vκ gi hi hκX hWv
  have hix : sr2lnklIx (sr2lnklG ent) Γ.Kc 2 s g cc 1 = ((s * Λ.G + g) * Γ.Kc + cc) * 2 + 1 := by
    unfold sr2lnklIx; rw [hG]
  rw [sr2lnkrefk_F_eq, hix]
  exact h.mono (by omega)

/-- The outside `O` digit rule. -/
theorem coo {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ} {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j κ' s g cc X CH CF OB : ℕ} (lκ : V.lκ < ℓ) (lj : V.lj < ℓ)
    (lj' : V.lj' < ℓ) (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = κ')
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκX : κ ≤ X) (hjX : j ≤ X)
    (hκ'X : κ' ≤ X)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((t * Λ.G * Γ.Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CF + OB : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrecxOo FF FI Λ V ℓ CH CF (sr2lnkreceOoutL Y CH CF)) env
      (sr2lnkreoOout Y g (sr2lnkreaAf Y t κ j (s, g, cc)) (sr2lnkreoF Y t κ' s g cc))
      (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X +
        sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm + 565 +
        15 * (sr2lnklG ent * CH * CF + 1)) := by
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hrA : ∀ g c q, 0 < Γ.rA g c q := sr2lnklR_pos _ _
  have hAf : ∀ x, Γ.af t x s g cc 1 < CH := fun x => by
    have h1 := sr2lnkl_fld_lt hrA hs hg hKc (show 1 < 5 by norm_num) x
    have h2 : Γ.rA g cc 1 = 2 ^ Γ.ch g := by
      unfold Sr2lnklGeo.rA sr2lnklR Sr2lnklGeo.wA; simp [hc]
    have := hCH g hg
    unfold Sr2lnklGeo.af; omega
  have hF : sr2lnkreoF Y t κ' s g cc < CF := by
    have h1 := sr2lnkl_fld_lt (sr2lnklR_pos Γ.ks _) hs hg hKc (show 1 < 2 by norm_num) κ'
      (r := Y.rF)
    have h2 : Y.rF g cc 1 ≤ 2 ^ Γ.ch g := by
      unfold Sr2lnkdSplit.rF sr2lnklR; simp only [hc, if_true, one_ne_zero, if_false]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have := hCF g hg
    unfold sr2lnkreoF; omega
  have a1 := caf hZ HF H hℓ V lκ lj ls lg lc vκ vj vs vg vc hs hg hc hκX hjX hWv hWd
  have a2 := cfx HF H hℓ V lj' ls lg lc vj' vs vg vc hs hg hc hκ'X hWv hWd
  have gg : Sr2lnkrexG W S PB D ν (.v V.lg) env g 15 :=
    vat (hℓ ▸ lg) vg (le_trans (by exact_mod_cast (show g ≤ t * Λ.G * Γ.Kc * 2 + Λ.G + 4 by
      have := HF.G; omega)) hWd)
  have gO := t3 (h := fun g a F => sr2lnkreoOout Y g a F) (H := sr2lnklG ent) (C1 := CH)
    (C2 := CF) gg a1 a2 hg (hAf _) hF (B := OB)
    (fun g' hg' _ _ _ _ => (sr2lnkreo_Oout_le Y g' _ _).trans (hOB g' hg')) hWO
  exact gO.mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The outside cell entry** `Eo κ j κ' (s, g, c)` at a real block. -/
theorem eo {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ} {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j κ' s g cc pp α X CH CF np K OB rad FR : ℕ} {pre T : List ℕ}
    (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ) (lTj' : V.lTj' < ℓ)
    (ls : V.ls < ℓ) (lg : V.lg < ℓ) (lc : V.lc < ℓ) (lnT : V.lnT < ℓ) (lnF : V.lnF < ℓ)
    (lnB : V.lnB < ℓ) (lpl : V.lpl < ℓ) (lFR : V.lFR < ℓ) (lp : V.lp < ℓ) (lα : V.lα < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = κ')
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vTj' : env.getD V.lTj' 0 = sr2lnkreaTix Y t κ' 0)
    (vs : env.getD V.ls 0 = s) (vg : env.getD V.lg 0 = g) (vc : env.getD V.lc 0 = cc)
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vnF : env.getD V.lnF 0 = Y.nFam t)
    (vnB : env.getD V.lnB 0 = Y.nBlk t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (vp : env.getD V.lp 0 = pp) (vα : env.getD V.lα 0 = α)
    (hs : s < t) (hg : g < sr2lnklG ent) (hc : cc < Γ.ks g) (hκ : κ < Y.nFam t)
    (hκ' : κ' < Y.nFam t)
    (hκX : κ ≤ X) (hjX : j ≤ X) (hκ'X : κ' ≤ X) (hp : pp < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hv : ∀ x ∈ pre, x < rad)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W)
    (hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CF + OB : ℕ) : ℤ) ≤ W)
    (hWT : ∀ y ∈ T, (y : ℤ) ≤ W) (hWTl : (T.length : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrecxEo FF FI Λ V ℓ CH CF np K (sr2lnklG ent) OB rad T
        (sr2lnkreceOoutL Y CH CF)) env
      (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ' (s, g, cc))
      (sr2lnkrecxTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
        (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X)
        (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm)
        (sr2lnklG ent) CH CF T.length) := by
  have hG := HF.G
  set M := Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 with hM
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWd
  have hTj := sr2lnkec_tagIx_lt Y t (sr2lnktMk Y t κ j)
  have hTj' := sr2lnkec_tagIx_lt Y t (sr2lnktMk Y t κ' 0)
  have hsplit : Y.nBlk t * (Y.nTag t + Y.nFam t) = Y.nBlk t * Y.nTag t + Y.nBlk t * Y.nFam t :=
    Nat.mul_add _ _ _
  have hKc : cc < Γ.Kc := lt_of_lt_of_le hc (Γ.ks_le g)
  have hnB : Y.nBlk t = t * Λ.G * Γ.Kc := by rw [hG]; rfl
  have hB1 : 1 ≤ Y.nBlk t := by
    rw [hnB]; exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt hs) (by omega))
      (Nat.zero_lt_of_lt hKc)
  have hTle : Y.nTag t ≤ Y.nBlk t * Y.nTag t := Nat.le_mul_of_pos_left _ (by omega)
  have hpreW : ∀ x ∈ pre, (x : ℤ) ≤ W := fun x hx => hWn _ (by have := hv x hx; omega)
  have gι := cdi hG H hℓ V lTj ls lg lc lnT lpl lFR vTj vs vg vc vnT vpl vFR
    (by unfold sr2lnkreaTix; exact hTj) hs hg hc hdig hFB hFS hpreW (rad := rad)
    (hWn _ (by omega))
  have gι' := cdi hG H hℓ V lTj' ls lg lc lnT lpl lFR vTj' vs vg vc vnT vpl vFR
    (by unfold sr2lnkreaTix; exact hTj') hs hg hc hdig hFB hFS hpreW (rad := rad)
    (hWn _ (by omega))
  have gφ := cdp hG H hℓ V lκ ls lg lc lnT lnF lnB lpl lFR vκ vs vg vc vnT vnF vnB vpl vFR hκ hs
    hg hc hdig hFB hFS hpreW (rad := rad) (hWn _ (by omega))
  have gφ' := cdp hG H hℓ V lj' ls lg lc lnT lnF lnB lpl lFR vj' vs vg vc vnT vnF vnB vpl vFR hκ'
    hs hg hc hdig hFB hFS hpreW (rad := rad) (hWn _ (by omega))
  have gO := coo hZ HF H hℓ V lκ lj lj' ls lg lc vκ vj vj' vs vg vc hs hg hc hκX hjX hκ'X hOB hCH
    hCF hWv (hWn _ (by omega)) hWO
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) env 1 10 := c (hWn _ (by omega))
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) env 0 10 := c (hWn _ (by omega))
  have gTj : Sr2lnkrexG W S PB D ν (.v V.lTj) env (sr2lnkreaTix Y t κ j) 15 :=
    vat (hℓ ▸ lTj) vTj (hWn _ (by unfold sr2lnkreaTix; omega))
  have gTj' : Sr2lnkrexG W S PB D ν (.v V.lTj') env (sr2lnkreaTix Y t κ' 0) 15 :=
    vat (hℓ ▸ lTj') vTj' (hWn _ (by unfold sr2lnkreaTix; omega))
  have ge := eq (p := .c 1) (q := .c 0) gTj gTj' (fun _ => g1) (fun _ => g0)
  have hbe : (if sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ' 0 then 1 else 0) =
      (if decide (sr2lnkreaTix Y t κ j = sr2lnkreaTix Y t κ' 0) = true then 1 else 0) := by simp
  rw [hbe] at ge
  have gg : Sr2lnkrexG W S PB D ν (.v V.lg) env g 15 := vat (hℓ ▸ lg) vg (hWn _ (by omega))
  have gα : Sr2lnkrexG W S PB D ν (.v V.lα) env α 15 := vat (hℓ ▸ lα) vα (hWn _ (by omega))
  have gp : Sr2lnkrexG W S PB D ν (.v V.lp) env pp 15 := vat (hℓ ▸ lp) vp (hWn _ (by omega))
  set Tv := sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length FI.wl.length wm
    (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X with hTv
  set TL := sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm
    with hTL
  set TD := sr2lnkrecxTD Tv TL (sr2lnklG ent) CH CF with hTD
  have hTD : 1000 ≤ TD ∧ Tv + TL + 565 + 15 * (sr2lnklG ent * CH * CF + 1) ≤ TD := by
    rw [hTD]; unfold sr2lnkrecxTD; omega
  obtain ⟨hT1, hT2⟩ := hTD
  have h0 : (if false = true then 1 else 0 : ℕ) = 0 := rfl
  have hk := ck (tb := TD) (T := T) (np := np) (K := K) (G := sr2lnklG ent) (OB := OB) (rad := rad)
    (.cons (h0 ▸ g0.mono (by omega)) (.cons (ge.mono (by omega)) (.cons (gφ'.mono (by omega))
    (.cons (gφ.mono (by omega)) (.cons (gι'.mono (by omega)) (.cons (gι.mono (by omega))
    (.cons (gO.mono hT2) (.cons (g1.mono (by omega)) (.cons (gg.mono (by omega))
    (.cons (gα.mono (by omega)) (.cons (gp.mono (by omega)) .nil)))))))))))
    (by decide) (by split_ifs <;> omega) (sr2lnkrece_D_le hv _) (sr2lnkrece_D_le hv _)
    (sr2lnkrece_D_le hv _) (sr2lnkrece_D_le hv _)
    ((sr2lnkreo_Oout_le Y g _ _).trans (hOB g hg)) (by norm_num) hg hα hp hWk hWT hWTl
  exact hk

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: block products of cell entries (`ModSr2LayNestedKindRamPeCp`)

Prefix `sr2lnkrecp`. `Π_β Ei κ j j' β` and `Π_β Eo κ j κ' β` as `bp` products of the cell
expressions of `ModSr2LayNestedKindRamPeCe/Cx`. The block levels of the cell are the loop levels
`ℓ, ℓ+1, ℓ+3` (`ℓ+2` holds `ks g`), see `sr2lnkrecpV`.

* **`Sr2lnkrexG.pei`**: `sr2lnkrekyBP ℓ Λ (sr2lnkreceEi … (sr2lnkrecpV V ℓ) (ℓ+4) …)` has value
  `((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T … κ j j')).prod`.
* **`Sr2lnkrexG.peo`**: the same with `Eo`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The cell levels with the block coordinates at the loop levels. -/
def sr2lnkrecpV (V : Sr2lnkreceLv) (ℓ : ℕ) : Sr2lnkreceLv :=
  { V with ls := ℓ, lg := ℓ + 1, lc := ℓ + 3 }

theorem sr2lnkrecp_get (env : List ℕ) (a b d e : ℕ) :
    (env ++ [a, b, d, e]).getD env.length 0 = a ∧
      (env ++ [a, b, d, e]).getD (env.length + 1) 0 = b ∧
      (env ++ [a, b, d, e]).getD (env.length + 3) 0 = e := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [List.getD_eq_getElem?_getD]

theorem sr2lnkrecp_left {env : List ℕ} (xs : List ℕ) {k x : ℕ} (hk : k < env.length)
    (h : env.getD k 0 = x) : (env ++ xs).getD k 0 = x := by
  rw [sr2lnkrexm_getD_left _ hk, h]

theorem sr2lnkrecp_getD_le {T : List ℕ} {TB : ℕ} (hT : ∀ y ∈ T, y ≤ TB) (i : ℕ) :
    T.getD i 0 ≤ TB := by
  rw [List.getD_eq_getElem?_getD]
  cases h : T[i]? with
  | none => simp
  | some y => simpa using hT y (List.mem_of_getElem? h)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
/-- **The inside block product.** -/
theorem pei {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ} {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j j' pp α X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
    (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ) (lTj' : V.lTj' < ℓ)
    (lnT : V.lnT < ℓ) (lnF : V.lnF < ℓ)
    (lnB : V.lnB < ℓ) (lpl : V.lpl < ℓ) (lFR : V.lFR < ℓ) (lp : V.lp < ℓ) (lα : V.lα < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = j')
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vTj' : env.getD V.lTj' 0 = sr2lnkreaTix Y t κ j')
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vnF : env.getD V.lnF 0 = Y.nFam t)
    (vnB : env.getD V.lnB 0 = Y.nBlk t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (vp : env.getD V.lp 0 = pp) (vα : env.getD V.lα 0 = α)
    (hκ : κ < Y.nFam t)
    (hκX : κ ≤ X) (hjX : j ≤ X) (hj'X : j' ≤ X) (hp : pp < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hv : ∀ x ∈ pre, x < rad) (hTB : ∀ y ∈ T, y ≤ TB)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W)
    (hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CH + OB : ℕ) : ℤ) ≤ W)
    (hWB : (((TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrekyBP ℓ Λ (sr2lnkreceEi FF FI Λ (sr2lnkrecpV V ℓ) (ℓ + 4) CH
        np K (sr2lnklG ent) OB rad T (sr2lnkreceOinL (Γ := Γ) CH))) env
      (((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkrekyTB t Λ.G Γ.Kc (sr2lnkreceTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length
        FI.wl.length wm (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X) (sr2lnklG ent) CH
        T.length)) := by
  have hG := HF.G
  have hWn : ∀ a : ℕ, a ≤ (TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWB
  have hb := bp H hℓ (B := TB + 1) (by omega)
    (f := fun s g c => sr2lnkreaEi Y t T np K OB rad pp α pre κ j j' (s, g, c))
    (fun s hs g hg c hc => by
      have hl : (env ++ [s, g, ks g, c]).length = ℓ + 4 := by simp [hℓ]
      obtain ⟨e1, e2, e3⟩ := sr2lnkrecp_get env s g (ks g) c
      rw [hℓ] at e1 e2 e3
      have hc' : c < Γ.ks g := by rw [← HF.ks g hg]; exact hc
      have L := fun {k x : ℕ} (hk : k < ℓ) (h : env.getD k 0 = x) =>
        sr2lnkrecp_left [s, g, ks g, c] (hℓ ▸ hk) h
      exact ei hZ HF (H.app [s, g, ks g, c]) hl (sr2lnkrecpV V ℓ)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega)
        (L lκ vκ) (L lj vj) (L lj' vj') (L lTj vTj) (L lTj' vTj') e1 e2 e3
        (L lnT vnT) (L lnF vnF) (L lnB vnB) (L lpl vpl) (L lFR vFR) (L lp vp) (L lα vα)
        hs (by omega) hc' hκ hκX hjX hj'X hp hα hOB hCH hdig hFB hFS hv hWv hWd hWk hWO
        (fun y hy => hWn _ (by have := hTB y hy; omega)) (hWn _ (by omega)))
    (fun s _ g _ c _ => by
      show sr2lnkreaEi Y t T np K OB rad pp α pre κ j j' (s, g, c) ≤ TB + 1
      unfold sr2lnkreaEi; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le hTB _))
    (hWn _ (by omega))
  rw [sr2lnkreky_blocks_prod]
  have hv : ∏ s ∈ range t, ∏ g ∈ range Λ.G, ∏ c ∈ range (ks g),
      sr2lnkreaEi Y t T np K OB rad pp α pre κ j j' (s, g, c) =
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range (Γ.ks g),
      sr2lnkreaEi Y t T np K OB rad pp α pre κ j j' (s, g, c) := by
    rw [← hG]
    refine prod_congr rfl fun s _ => prod_congr rfl fun g hg => ?_
    rw [HF.ks g (mem_range.1 hg)]
  rw [← hv]
  exact hb

set_option maxHeartbeats 1000000 in
/-- **The outside block product.** -/
theorem peo {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {env : List ℕ} {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ j j' pp α X CH CF np K OB rad FR TB : ℕ} {pre T : List ℕ}
    (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ) (lTj' : V.lTj' < ℓ)
    (lnT : V.lnT < ℓ) (lnF : V.lnF < ℓ)
    (lnB : V.lnB < ℓ) (lpl : V.lpl < ℓ) (lFR : V.lFR < ℓ) (lp : V.lp < ℓ) (lα : V.lα < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j) (vj' : env.getD V.lj' 0 = j')
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vTj' : env.getD V.lTj' 0 = sr2lnkreaTix Y t j' 0)
    (vnT : env.getD V.lnT 0 = Y.nTag t) (vnF : env.getD V.lnF 0 = Y.nFam t)
    (vnB : env.getD V.lnB 0 = Y.nBlk t) (vpl : env.getD V.lpl 0 = pre.length)
    (vFR : env.getD V.lFR 0 = FR) (vp : env.getD V.lp 0 = pp) (vα : env.getD V.lα 0 = α)
    (hκ : κ < Y.nFam t) (hκ' : j' < Y.nFam t)
    (hκX : κ ≤ X) (hjX : j ≤ X) (hj'X : j' ≤ X) (hp : pp < np) (hα : α < K)
    (hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB) (hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH)
    (hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF)
    (hdig : Sr2lcDigitsAt ν FR pre) (hFB : FR + pre.length ≤ PB) (hFS : FR + pre.length ≤ S)
    (hv : ∀ x ∈ pre, x < rad) (hTB : ∀ y ∈ T, y ≤ TB)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W)
    (hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W)
    (hWO : ((sr2lnklG ent * CH * CF + OB : ℕ) : ℤ) ≤ W)
    (hWB : (((TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrekyBP ℓ Λ (sr2lnkrecxEo FF FI Λ (sr2lnkrecpV V ℓ) (ℓ + 4) CH
        CF np K (sr2lnklG ent) OB rad T (sr2lnkreceOoutL Y CH CF))) env
      (((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkrekyTB t Λ.G Γ.Kc (sr2lnkrecxTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length
        FI.wl.length wm (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X)
        (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm)
        (sr2lnklG ent) CH CF T.length)) := by
  have hG := HF.G
  have hWn : ∀ a : ℕ, a ≤ (TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hWB
  have hb := bp H hℓ (B := TB + 1) (by omega)
    (f := fun s g c => sr2lnkreaEo Y t T np K OB rad pp α pre κ j j' (s, g, c))
    (fun s hs g hg c hc => by
      have hl : (env ++ [s, g, ks g, c]).length = ℓ + 4 := by simp [hℓ]
      obtain ⟨e1, e2, e3⟩ := sr2lnkrecp_get env s g (ks g) c
      rw [hℓ] at e1 e2 e3
      have hc' : c < Γ.ks g := by rw [← HF.ks g hg]; exact hc
      have L := fun {k x : ℕ} (hk : k < ℓ) (h : env.getD k 0 = x) =>
        sr2lnkrecp_left [s, g, ks g, c] (hℓ ▸ hk) h
      exact eo hZ HF (H.app [s, g, ks g, c]) hl (sr2lnkrecpV V ℓ)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega)
        (L lκ vκ) (L lj vj) (L lj' vj') (L lTj vTj) (L lTj' vTj') e1 e2 e3
        (L lnT vnT) (L lnF vnF) (L lnB vnB) (L lpl vpl) (L lFR vFR) (L lp vp) (L lα vα)
        hs (by omega) hc' hκ hκ' hκX hjX hj'X hp hα hOB hCH hCF hdig hFB hFS hv hWv hWd hWk hWO
        (fun y hy => hWn _ (by have := hTB y hy; omega)) (hWn _ (by omega)))
    (fun s _ g _ c _ => by
      show sr2lnkreaEo Y t T np K OB rad pp α pre κ j j' (s, g, c) ≤ TB + 1
      unfold sr2lnkreaEo; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le hTB _))
    (hWn _ (by omega))
  rw [sr2lnkreky_blocks_prod]
  have hv : ∏ s ∈ range t, ∏ g ∈ range Λ.G, ∏ c ∈ range (ks g),
      sr2lnkreaEo Y t T np K OB rad pp α pre κ j j' (s, g, c) =
      ∏ s ∈ range t, ∏ g ∈ range (sr2lnklG ent), ∏ c ∈ range (Γ.ks g),
      sr2lnkreaEo Y t T np K OB rad pp α pre κ j j' (s, g, c) := by
    rw [← hG]
    refine prod_congr rfl fun s _ => prod_congr rfl fun g hg => ?_
    rw [HF.ks g (mem_range.1 hg)]
  rw [← hv]
  exact hb

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: `Pc` and `QBF` as expressions (`ModSr2LayNestedKindRamPeQb`)

Prefix `sr2lnkreqb`.

* `sr2lnkreqbBS ℓ Λ b`: the **sum** over the real blocks (the companion of `sr2lnkrekyBP`;
  `b` sees `s, g, ks g, c` at levels `ℓ … ℓ + 3`). Rule **`Sr2lnkrexG.qbbs`**.
* **`Sr2lnkrexG.pc`**: `sr2lnkreqbPcE ℓ Λ` has value `sr2lnkbrPc Γ t`.
* **`Sr2lnkrexG.qbf`**: `sr2lnkreqbQE FF Λ V ℓ CF` has value `sr2lnkreaQBF Y t κ'`
  (`κ'` at level `V.lj'`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The sum over the real blocks** of `b` (environment length `ℓ`). -/
def sr2lnkreqbBS (ℓ : ℕ) (Λ : Sr2lnkrexrL) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (v Λ.lt) (c 0)
    (red .sum (c Λ.G) (c 0)
      (lett (ld (add (v Λ.lP) (add (c Λ.kOff) (v (ℓ + 1)))))
        (red .sum (v (ℓ + 2)) (c 0) b)))

theorem sr2lnkreqb_sum_le (m B : ℕ) (f : ℕ → ℕ) (h : ∀ i < m, f i ≤ B) :
    ∑ i ∈ range m, f i ≤ m * B := by
  have := Finset.sum_le_card_nsmul (range m) f B (fun i hi => h i (mem_range.1 hi))
  simpa using this

section Tables

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)

/-- `fT g + oT g`. -/
def sr2lnkreqbPcL : List ℕ := List.ofFn fun g : Fin (sr2lnklG ent) => Γ.fT g + Γ.oT g

/-- `fT g + bW g`. -/
def sr2lnkreqbFbL : List ℕ := List.ofFn fun g : Fin (sr2lnklG ent) => Γ.fT g + Y.bW g

/-- `Qt g F` at `g · CF + F`. -/
def sr2lnkreqbQtL (CF : ℕ) : List ℕ :=
  sr2lnkreceT3 (sr2lnklG ent) 1 CF fun g _ F => sr2lnkreoQt Y g F

theorem sr2lnkreqb_ofFn_getD {n : ℕ} (f : Fin n → ℕ) {g : ℕ} (hg : g < n) :
    (List.ofFn f).getD g 0 = f ⟨g, hg⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_ofFn]

theorem sr2lnkreqb_ofFn_le {n B : ℕ} (f : Fin n → ℕ) (h : ∀ g, f g ≤ B) :
    ∀ y ∈ List.ofFn f, y ≤ B := by
  intro y hy
  obtain ⟨g, rfl⟩ := (List.mem_ofFn' _ _).1 hy
  exact h g

theorem sr2lnkreqb_Qt_le (g F : ℕ) : sr2lnkreoQt Y g F ≤ Γ.oT g + Γ.oS g := by
  unfold sr2lnkreoQt
  exact (card_le_univ _).trans (by simp)

end Tables

/-- The `Pc` expression. -/
def sr2lnkreqbPcE {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (ℓ : ℕ) (Λ : Sr2lnkrexrL) :
    Sr2lnkrexE :=
  sr2lnkreqbBS ℓ Λ (tab (sr2lnkreqbPcL (Γ := Γ)) (v (ℓ + 1)))

/-- The `QBF` expression (`κ'` at level `V.lj'`). -/
def sr2lnkreqbQE {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (ℓ CF : ℕ) : Sr2lnkrexE :=
  sr2lnkreqbBS ℓ Λ (add (tab (sr2lnkreqbFbL Y) (v (ℓ + 1)))
    (tab (sr2lnkreqbQtL Y CF)
      (sr2lnkreceI3 1 CF (v (ℓ + 1)) (c 0) (sr2lnkrecxF FF Λ (sr2lnkrecpV V ℓ) (ℓ + 4)))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 2000000 in
/-- **A sum over the real blocks.** -/
theorem qbbs {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ) {b : Sr2lnkrexE}
    {f : ℕ → ℕ → ℕ → ℕ} {B tb : ℕ}
    (hb : ∀ s < t, ∀ g < Λ.G, ∀ c < ks g,
      Sr2lnkrexG W S PB D ν b (env ++ [s, g, ks g, c]) (f s g c) tb)
    (hf : ∀ s < t, ∀ g < Λ.G, ∀ c < ks g, f s g c ≤ B)
    (hW : ((t * Λ.G * Kc * B + t + Λ.G + Kc + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreqbBS ℓ Λ b) env
      (∑ s ∈ range t, ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), f s g c)
      (sr2lnkrekyTB t Λ.G Kc tb) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Kc * B + t + Λ.G + Kc + 2 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hSW := H.SW
  have hlP := H.lP
  have gt : Sr2lnkrexG W S PB D ν (.v Λ.lt) env t 15 := vat H.lt H.vt (hWn _ (by omega))
  have T2 : ∀ g < Λ.G, ks g * (tb + 50) ≤ Kc * (tb + 50) := fun g hg =>
    Nat.mul_le_mul_right _ (H.ksle g hg)
  -- bounds of the partial sums
  have hC : ∀ s < t, ∀ g < Λ.G, ∑ c ∈ range (ks g), f s g c ≤ Kc * B := fun s hs g hg =>
    (sr2lnkreqb_sum_le _ B _ fun c hc => hf s hs g hg c hc).trans
      (Nat.mul_le_mul_right _ (H.ksle g hg))
  have hGs : ∀ s < t, ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), f s g c ≤ Λ.G * (Kc * B) :=
    fun s hs => sr2lnkreqb_sum_le _ _ _ fun g hg => hC s hs g hg
  have hTs : ∑ s ∈ range t, ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), f s g c ≤
      t * (Λ.G * (Kc * B)) := sr2lnkreqb_sum_le _ _ _ fun s hs => hGs s hs
  have e3 : t * (Λ.G * (Kc * B)) = t * Λ.G * Kc * B := by ring
  -- the inner sum over `c`
  have hin : ∀ s < t, ∀ g < Λ.G,
      Sr2lnkrexG W S PB D ν (.lett (.ld (.add (.v Λ.lP) (.add (.c Λ.kOff) (.v (env.length + 1)))))
        (.red .sum (.v (env.length + 2)) (.c 0) b)) (env ++ [s] ++ [g])
        (∑ c ∈ range (ks g), f s g c) (Kc * (tb + 50) + 165) := by
    intro s hs g hg
    have h1 : 1 ≤ t * Λ.G := Nat.one_le_iff_ne_zero.2 (by
      have := Nat.mul_pos (show 0 < t by omega) (show 0 < Λ.G by omega); omega)
    have hKB : Kc * B ≤ t * Λ.G * Kc * B := by
      calc Kc * B = 1 * (Kc * B) := (one_mul _).symm
        _ ≤ (t * Λ.G) * (Kc * B) := Nat.mul_le_mul_right _ h1
        _ = t * Λ.G * Kc * B := by ring
    set e2 := env ++ [s] ++ [g] with he2
    have l2 : e2.length = env.length + 2 := by simp [he2]
    have gP : Sr2lnkrexG W S PB D ν (.v Λ.lP) e2 P 15 :=
      vat (by omega) (by rw [he2, List.append_assoc, sr2lnkrexm_getD_left _ H.lP, H.vP])
        (le_trans (by exact_mod_cast (show P ≤ S by have := H.kS; omega)) hSW)
    have gO : Sr2lnkrexG W S PB D ν (.c Λ.kOff) e2 Λ.kOff 10 :=
      c (le_trans (by exact_mod_cast (show Λ.kOff ≤ S by have := H.kS; omega)) hSW)
    have gg : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) e2 g 15 :=
      vat (by omega) (by rw [he2, sr2lnkrexr_getD_last _ _ _ (by simp)]) (hWn _ (by omega))
    have a1 := add gO gg (le_trans (by exact_mod_cast (show Λ.kOff + g ≤ S by
      have := H.kS; omega)) hSW)
    have a2 := add gP a1 (le_trans (by exact_mod_cast (show P + (Λ.kOff + g) ≤ S by
      have := H.kS; omega)) hSW)
    have gk := ldv a2 (by have := H.kS; omega) (Or.inr (by have := H.kB; omega)) (H.hks g hg)
      (hWn _ (by have := H.ksle g hg; omega))
    set e3 := e2 ++ [ks g] with he3
    have gkv : Sr2lnkrexG W S PB D ν (.v (env.length + 2)) e3 (ks g) 15 :=
      vat (by simp [he3, l2]) (by rw [he3, sr2lnkrexr_getD_last _ _ _ l2.symm])
        (hWn _ (by have := H.ksle g hg; omega))
    have hsm := sum (tb := tb) (fun c => f s g c) gkv
      (by have := hWn (ks g + 1) (by have := H.ksle g hg; omega); push_cast at this; omega)
      (fun c hc => by
        have e : e3 ++ [c] = env ++ [s, g, ks g, c] := by simp [he3, he2]
        rw [e]; exact hb s hs g hg c hc)
      (hWn _ (by have := hC s hs g hg; omega))
    refine (lett gk hsm).mono ?_
    have := T2 g hg
    omega
  -- the middle sum over `g`
  have hmid : ∀ s < t,
      Sr2lnkrexG W S PB D ν (.red .sum (.c Λ.G) (.c 0)
        (.lett (.ld (.add (.v Λ.lP) (.add (.c Λ.kOff) (.v (env.length + 1)))))
          (.red .sum (.v (env.length + 2)) (.c 0) b))) (env ++ [s])
        (∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), f s g c)
        (Λ.G * (Kc * (tb + 50) + 215) + 50) := by
    intro s hs
    have gG : Sr2lnkrexG W S PB D ν (.c Λ.G) (env ++ [s]) Λ.G 10 := c (hWn _ (by omega))
    have hle : Λ.G * (Kc * B) ≤ t * Λ.G * Kc * B := by
      calc Λ.G * (Kc * B) = 1 * (Λ.G * (Kc * B)) := (one_mul _).symm
        _ ≤ t * (Λ.G * (Kc * B)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := e3
    have hsm := sum (tb := Kc * (tb + 50) + 165) (fun g => ∑ c ∈ range (ks g), f s g c) gG
      (by have := hWn (Λ.G + 1) (by omega); push_cast at this; omega)
      (fun g hg => hin s hs g hg) (hWn _ (by have := hGs s hs; omega))
    refine hsm.mono ?_
    have h1 : Λ.G * (Kc * (tb + 50) + 165 + 50) = Λ.G * (Kc * (tb + 50) + 215) := by ring_nf
    omega
  -- the outer sum over `s`
  have hsm := sum (tb := Λ.G * (Kc * (tb + 50) + 215) + 50)
    (fun s => ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), f s g c) gt
    (by have := hWn (t + 1) (by omega); push_cast at this; omega)
    (fun s hs => hmid s hs) (hWn _ (by omega))
  refine hsm.mono ?_
  unfold sr2lnkrekyTB
  have h1 : t * (Λ.G * (Kc * (tb + 50) + 215) + 50 + 50) =
      t * (Λ.G * (Kc * (tb + 50) + 215) + 100) := by ring_nf
  omega

theorem sr2lnkreqb_get4 (env : List ℕ) (s g d c : ℕ) :
    (env ++ [s, g, d, c]).getD (env.length + 1) 0 = g ∧ (env ++ [s, g, d, c]).length =
      env.length + 4 := by
  simp [List.getD_eq_getElem?_getD]

/-- **`Pc`.** -/
theorem pc {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ) {B : ℕ}
    (hB : ∀ g < sr2lnklG ent, Γ.fT g + Γ.oT g ≤ B)
    (hW : ((t * Λ.G * Γ.Kc * B + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent + B : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreqbPcE Γ ℓ Λ) env (sr2lnkbrPc Γ t)
      (sr2lnkrekyTB t Λ.G Γ.Kc (15 + 15 * (sr2lnklG ent + 1))) := by
  have hG := HF.G
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Γ.Kc * B + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent + B →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hl : (sr2lnkreqbPcL (Γ := Γ)).length = sr2lnklG ent := List.length_ofFn
  have hb := qbbs (b := .tab (sr2lnkreqbPcL (Γ := Γ)) (.v (ℓ + 1))) H hℓ (B := B)
    (tb := 15 + 15 * (sr2lnklG ent + 1)) (f := fun _ g _ => Γ.fT g + Γ.oT g)
    (fun s hs g hg c hc => by
      obtain ⟨e1, e2⟩ := sr2lnkreqb_get4 env s g (ks g) c
      rw [hℓ] at e1 e2
      have gv : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (env ++ [s, g, ks g, c]) g 15 :=
        vat (by omega) e1 (hWn _ (by omega))
      have h1 := tab (l := sr2lnkreqbPcL (Γ := Γ)) gv (fun y hy => hWn _ (by
        have := sr2lnkreqb_ofFn_le _ (fun g : Fin (sr2lnklG ent) => hB g g.isLt) y hy; omega))
        (by rw [hl]; exact hWn _ (by omega))
      have hv : (sr2lnkreqbPcL (Γ := Γ)).getD g 0 = Γ.fT g + Γ.oT g :=
        sr2lnkreqb_ofFn_getD _ (by omega)
      rw [hv, hl] at h1
      exact h1)
    (fun s _ g hg _ _ => hB g (by omega)) (hWn _ (by omega))
  have e : sr2lnkbrPc Γ t =
      ∑ s ∈ range t, ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g), (Γ.fT g + Γ.oT g) := by
    unfold sr2lnkbrPc
    rw [hG, Finset.sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun g hg => ?_
    rw [HF.ks g (by rw [hG]; exact mem_range.1 hg)]
  rw [e]
  exact hb

/-- The time of the `QBF` body. -/
def sr2lnkreqbTQ (G CF TF : ℕ) : ℕ := 15 * (G + 1) + 15 * (G * 1 * CF + 1) + TF + 400

set_option maxHeartbeats 2000000 in
/-- **`QBF κ'`** (`κ'` at level `V.lj'`). -/
theorem qbf {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) {P t : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (V : Sr2lnkreceLv) {κ' X CF B : ℕ} (lj' : V.lj' < ℓ) (vκ : env.getD V.lj' 0 = κ')
    (hκX : κ' ≤ X) (hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF)
    (hB : ∀ g < sr2lnklG ent, Γ.fT g + Y.bW g + (Γ.oT g + Γ.oS g) ≤ B)
    (hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W)
    (hWd : ((t * Λ.G * Γ.Kc * 2 + Λ.G + 4 : ℕ) : ℤ) ≤ W)
    (hW : ((t * Λ.G * Γ.Kc * B + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + B : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreqbQE Y FF Λ V ℓ CF) env (sr2lnkreaQBF Y t κ')
      (sr2lnkrekyTB t Λ.G Γ.Kc (sr2lnkreqbTQ (sr2lnklG ent) CF
        (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm))) := by
  have hG := HF.G
  have hWn : ∀ a : ℕ, a ≤ t * Λ.G * Γ.Kc * B + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + B →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have hl : (sr2lnkreqbFbL Y).length = sr2lnklG ent := List.length_ofFn
  have hb := qbbs (b := .add (.tab (sr2lnkreqbFbL Y) (.v (ℓ + 1)))
      (.tab (sr2lnkreqbQtL Y CF)
        (sr2lnkreceI3 1 CF (.v (ℓ + 1)) (.c 0) (sr2lnkrecxF FF Λ (sr2lnkrecpV V ℓ) (ℓ + 4)))))
    H hℓ (B := B)
    (tb := sr2lnkreqbTQ (sr2lnklG ent) CF
      (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm))
    (f := fun s g c => Γ.fT g + Y.bW g + sr2lnkreoQt Y g (sr2lnkreoF Y t κ' s g c))
    (fun s hs g hg c hc => by
      have hg' : g < sr2lnklG ent := by omega
      have hc' : c < Γ.ks g := by rw [← HF.ks g hg]; exact hc
      have hKc : c < Γ.Kc := lt_of_lt_of_le hc' (Γ.ks_le g)
      obtain ⟨e1, e2⟩ := sr2lnkreqb_get4 env s g (ks g) c
      obtain ⟨f1, -, f3⟩ := sr2lnkrecp_get env s g (ks g) c
      rw [hℓ] at e1 e2 f1 f3
      have gv : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (env ++ [s, g, ks g, c]) g 15 :=
        vat (by omega) e1 (hWn _ (by omega))
      have hB1 := hB g hg'
      have h1 := tab (l := sr2lnkreqbFbL Y) gv (fun y hy => hWn _ (by
        have := sr2lnkreqb_ofFn_le (fun g : Fin (sr2lnklG ent) => Γ.fT g + Y.bW g) (B := B)
          (fun g => by have := hB g g.isLt; omega) y hy; omega))
        (by rw [hl]; exact hWn _ (by
          have : sr2lnklG ent ≤ sr2lnklG ent * CF := Nat.le_mul_of_pos_right _ (by
            have := hCF g hg'; have := Nat.one_le_two_pow (n := Γ.ch g); omega)
          omega))
      have hv : (sr2lnkreqbFbL Y).getD g 0 = Γ.fT g + Y.bW g :=
        sr2lnkreqb_ofFn_getD _ (by omega)
      rw [hv, hl] at h1
      have hF : sr2lnkreoF Y t κ' s g c < CF := by
        have h1 := sr2lnkl_fld_lt (sr2lnklR_pos Γ.ks _) hs hg' hKc (show 1 < 2 by norm_num) κ'
          (r := Y.rF)
        have h2 : Y.rF g c 1 ≤ 2 ^ Γ.ch g := by
          unfold Sr2lnkdSplit.rF sr2lnklR; simp only [hc', if_true, one_ne_zero, if_false]
          exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
        have := hCF g hg'
        unfold sr2lnkreoF; omega
      have gF := cfx HF (H.app [s, g, ks g, c]) e2 (sr2lnkrecpV V ℓ)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (by simp only [sr2lnkrecpV]; omega) (by simp only [sr2lnkrecpV]; omega)
        (sr2lnkrecp_left _ (hℓ ▸ lj') vκ) f1 e1 f3 hs hg' hc' hκX hWv hWd
      have g0 : Sr2lnkrexG W S PB D ν (.c 0) (env ++ [s, g, ks g, c]) 0 10 :=
        Sr2lnkrexG.c (hWn _ (by omega))
      have hQ := t3 (h := fun g _ F => sr2lnkreoQt Y g F) (H := sr2lnklG ent) (C1 := 1)
        (C2 := CF) gv g0 gF hg' (by omega) hF (B := B)
        (fun g' hg' _ _ z _ => (sr2lnkreqb_Qt_le Y g' z).trans (by
          have := hB g' hg'; omega))
        (hWn _ (by rw [Nat.mul_one]; omega))
      have hadd := add h1 hQ (hWn _ (by
        have := sr2lnkreqb_Qt_le Y g (sr2lnkreoF Y t κ' s g c); omega))
      refine hadd.mono ?_
      unfold sr2lnkreqbTQ
      omega)
    (fun s _ g hg _ _ => by
      have := sr2lnkreqb_Qt_le Y g (sr2lnkreoF Y t κ' s g ‹ℕ›); have := hB g (by omega)
      show Γ.fT g + Y.bW g + sr2lnkreoQt Y g _ ≤ B
      omega) (hWn _ (by omega))
  have e : sr2lnkreaQBF Y t κ' = ∑ s ∈ range t, ∑ g ∈ range Λ.G, ∑ c ∈ range (ks g),
      (Γ.fT g + Y.bW g + sr2lnkreoQt Y g (sr2lnkreoF Y t κ' s g c)) := by
    unfold sr2lnkreaQBF
    rw [hG, Finset.sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun g hg => ?_
    rw [HF.ks g (by rw [hG]; exact mem_range.1 hg)]
  rw [e]
  exact hb

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: the mass of a tag as an expression (`ModSr2LayNestedKindRamPeMs`)

Prefix `sr2lnkrems`.

* **`sr2lnkrems_mass`** (math): with the CSR row offsets `lo` (`|L r j| = lo(r·numJ+j+1) −
  lo(r·numJ+j)`) and the pool words `xj j = π j`,
  `mass(mk κ j) = Σ_{j0<numJ} [tagIx (xj j0) = Tix κ j] · Σ_{r<numR} (lo(r·numJ+j0+1) − lo(r·numJ+j0))`.
* `Sr2lnkrexG.cs`: the column sum `sr2lnkremsCs` (reads `L_OFF`).
* **`Sr2lnkrexG.ms`**: the mass expression `sr2lnkremsE` (reads `POOL` and `L_OFF`; the code `T`
  at level `lT`). Time `sr2lnkremsT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Math -/

section Math

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The column sum of the CSR offsets. -/
def sr2lnkremsCol (lo : ℕ → ℕ) (nR nJ j : ℕ) : ℕ :=
  ∑ r ∈ range nR, (lo (r * nJ + j + 1) - lo (r * nJ + j))

/-- **The mass of `mk κ j` from the CSR offsets and the pool words.** -/
theorem sr2lnkrems_mass (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (lo : ℕ → ℕ)
    (hlo : ∀ (r : Fin numR) (j : Fin numJ),
      (inst.L r j).card = lo (r.val * numJ + j.val + 1) - lo (r.val * numJ + j.val))
    (xj : ℕ → ℕ) (hxj : ∀ j : Fin numJ, xj j.val = (π j).val) (κ j : ℕ) :
    sr2lnkprMass Γ t inst π (sr2lnktMk Y t κ j) =
      ∑ j0 ∈ range numJ, if Y.tagIx t (xj j0) = sr2lnkreaTix Y t κ j then
        sr2lnkremsCol lo numR numJ j0 else 0 := by
  unfold sr2lnkprMass
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Fin.sum_univ_eq_sum_range (fun j0 => if Y.tagIx t (xj j0) = sr2lnkreaTix Y t κ j then
    sr2lnkremsCol lo numR numJ j0 else 0) numJ]
  refine sum_congr rfl fun j0 _ => ?_
  rw [hxj j0]
  by_cases h : Γ.tag t (π j0).val = sr2lnktMk Y t κ j
  · rw [if_pos ((sr2lnkrefk_tag_iff Y t hZ _ κ j).1 h)]
    simp only [h, if_true]
    unfold sr2lnkremsCol
    rw [← Fin.sum_univ_eq_sum_range (fun r => lo (r * numJ + j0.val + 1) - lo (r * numJ + j0.val))
      numR]
    exact sum_congr rfl fun r _ => hlo r j0
  · rw [if_neg (fun h' => h ((sr2lnkrefk_tag_iff Y t hZ _ κ j).2 h'))]
    simp only [h, if_false, sum_const_zero]

theorem sr2lnkrems_col_le (lo : ℕ → ℕ) (nR nJ j Lm : ℕ) (h : ∀ idx, lo idx ≤ Lm) :
    sr2lnkremsCol lo nR nJ j ≤ nR * Lm := by
  unfold sr2lnkremsCol
  calc ∑ r ∈ range nR, (lo (r * nJ + j + 1) - lo (r * nJ + j)) ≤ ∑ _r ∈ range nR, Lm :=
        sum_le_sum fun r _ => le_trans (Nat.sub_le _ _) (h _)
    _ = nR * Lm := by simp

end Math

/-! ## 2. The expressions -/

/-- The column sum (environment length `ℓ`; `L_OFF`, `numR`, `numJ`, `j` at levels
`lLO lnR lnJ lj`). -/
def sr2lnkremsCs (ℓ lLO lnR lnJ lj : ℕ) : Sr2lnkrexE :=
  red .sum (v lnR) (c 0)
    (sub (ld (add (v lLO) (add (add (mul (v ℓ) (v lnJ)) (v lj)) (c 1))))
      (ld (add (v lLO) (add (mul (v ℓ) (v lnJ)) (v lj)))))

/-- **The mass expression** (environment length `ℓ`; `POOL`, `L_OFF`, `numR`, `numJ` and the
tag code `T` at levels `lPO lLO lnR lnJ lT`). -/
def sr2lnkremsE (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ℓ lPO lLO lnR lnJ lT : ℕ) :
    Sr2lnkrexE :=
  red .sum (v lnJ) (c 0)
    (lett (ld (add (v lPO) (v ℓ)))
      (eq (sr2lnkrefkE FT FA Λ (ℓ + 2) (ℓ + 1)) (v lT) (sr2lnkremsCs (ℓ + 2) lLO lnR lnJ ℓ)
        (c 0)))

/-- The word bound of the mass. -/
def sr2lnkremsW (nR nJ LO POOL Lm : ℕ) : ℕ :=
  max (LO + nR * nJ + 2) (max (POOL + nJ + 2)
    (nR * nJ + nJ + nJ * (nR * Lm) + nR * Lm + nR + Lm + 2))

/-- The time of the mass (`TT` the time of a tag code). -/
def sr2lnkremsT (nR nJ TT : ℕ) : ℕ := 55 + nJ * (TT + 380 * nR + 305)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lnkrems_ix {r nR nJ j : ℕ} (hr : r < nR) (hj : j < nJ) : r * nJ + j + 1 ≤ nR * nJ := by
  have : (r + 1) * nJ ≤ nR * nJ := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, one_mul] at this
  omega

set_option maxHeartbeats 2000000 in
/-- **The column sum.** -/
theorem cs {env : List ℕ} {ℓ lLO lnR lnJ lj : ℕ} (hℓ : env.length = ℓ) {LO nR nJ j Lm : ℕ}
    {lo : ℕ → ℕ} (h1 : lLO < ℓ) (h2 : lnR < ℓ) (h3 : lnJ < ℓ) (h4 : lj < ℓ)
    (v1 : env.getD lLO 0 = LO) (v2 : env.getD lnR 0 = nR) (v3 : env.getD lnJ 0 = nJ)
    (v4 : env.getD lj 0 = j) (hj : j < nJ)
    (hlo : ∀ idx ≤ nR * nJ, ν (LO + idx) = (lo idx : ℤ)) (hle : ∀ idx, lo idx ≤ Lm)
    (hB : LO + nR * nJ < PB) (hS : LO + nR * nJ < S)
    (hW : ((sr2lnkremsW nR nJ LO 0 Lm : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkremsCs ℓ lLO lnR lnJ lj) env (sr2lnkremsCol lo nR nJ j)
      (55 + nR * 380) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkremsW nR nJ LO 0 Lm → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have gR : Sr2lnkrexG W S PB D ν (.v lnR) env nR 15 :=
    vat h2 v2 (hWn _ (by unfold sr2lnkremsW; omega))
  have hcol := sr2lnkrems_col_le lo nR nJ j Lm hle
  refine (sum (tb := 330) (fun r => lo (r * nJ + j + 1) - lo (r * nJ + j)) gR
    (by have := hWn (nR + 1) (by unfold sr2lnkremsW; omega); push_cast at this ⊢; omega)
    (fun r hr => ?_) (hWn _ (by unfold sr2lnkremsW; unfold sr2lnkremsCol at hcol; omega))).mono
    (by omega)
  have hix := sr2lnkrems_ix hr hj
  have hrJ : r * nJ ≤ nR * nJ := by omega
  have e1 : (env ++ [r]).length = env.length + 1 := by simp
  have g0 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [r]) r 15 :=
    vat (by simp) (sr2lnkrexr_getD_last _ _ _ rfl) (hWn r (by unfold sr2lnkremsW; omega))
  have gLO : Sr2lnkrexG W S PB D ν (.v lLO) (env ++ [r]) LO 15 :=
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ h1, v1])
      (hWn _ (by unfold sr2lnkremsW; omega))
  have gJ : Sr2lnkrexG W S PB D ν (.v lnJ) (env ++ [r]) nJ 15 :=
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ h3, v3])
      (hWn _ (by unfold sr2lnkremsW; omega))
  have gj : Sr2lnkrexG W S PB D ν (.v lj) (env ++ [r]) j 15 :=
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ h4, v4])
      (hWn _ (by unfold sr2lnkremsW; omega))
  have g1 : Sr2lnkrexG W S PB D ν (.c 1) (env ++ [r]) 1 10 :=
    c (hWn _ (by unfold sr2lnkremsW; omega))
  have m1 := mul g0 gJ (hWn _ (by unfold sr2lnkremsW; omega))
  have a1 := add m1 gj (hWn _ (by unfold sr2lnkremsW; omega))
  have a2 := add a1 g1 (hWn _ (by unfold sr2lnkremsW; omega))
  have a3 := add gLO a2 (hWn _ (by unfold sr2lnkremsW; omega))
  have l1 := ldv a3 (by omega) (Or.inl (by omega)) (hlo _ hix)
    (hWn _ (by have := hle (r * nJ + j + 1); unfold sr2lnkremsW; omega))
  have b3 := add gLO a1 (hWn _ (by unfold sr2lnkremsW; omega))
  have l2 := ldv b3 (by omega) (Or.inl (by omega)) (hlo _ (by omega))
    (hWn _ (by have := hle (r * nJ + j); unfold sr2lnkremsW; omega))
  exact (sub l1 l2).mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **The mass of a tag code `T`.** -/
theorem ms {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
    (HF : Sr2lnkretxH Y FT FF FI Λ ks wm) (HA : Sr2lnkrefkH Γ FA Λ ks wm) {env : List ℕ}
    {P t : ℕ} (H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks) {ℓ lPO lLO lnR lnJ lT : ℕ}
    (hℓ : env.length = ℓ) {POOL LO nR nJ T Lm X : ℕ} {lo xj : ℕ → ℕ}
    (h0 : lPO < ℓ) (h1 : lLO < ℓ) (h2 : lnR < ℓ) (h3 : lnJ < ℓ) (h5 : lT < ℓ)
    (v0 : env.getD lPO 0 = POOL) (v1 : env.getD lLO 0 = LO) (v2 : env.getD lnR 0 = nR)
    (v3 : env.getD lnJ 0 = nJ) (v5 : env.getD lT 0 = T)
    (hpool : ∀ j < nJ, ν (POOL + j) = (xj j : ℤ)) (hxX : ∀ j < nJ, xj j ≤ X)
    (hPB : POOL + nJ ≤ PB) (hPS : POOL + nJ ≤ S)
    (hlo : ∀ idx ≤ nR * nJ, ν (LO + idx) = (lo idx : ℤ)) (hle : ∀ idx, lo idx ≤ Lm)
    (hB : LO + nR * nJ < PB) (hS : LO + nR * nJ < S)
    (hW : ((sr2lnkremsW nR nJ LO POOL Lm + T : ℕ) : ℤ) ≤ W)
    (hWt : ((16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkremsE FT FA Λ ℓ lPO lLO lnR lnJ lT) env
      (∑ j0 ∈ range nJ, if Y.tagIx t (xj j0) = T then sr2lnkremsCol lo nR nJ j0 else 0)
      (sr2lnkremsT nR nJ (sr2lnkrefkT (t * Λ.G * Γ.Kc) FT.wl.length FA.wl.length wm
        (sr2lnkrefkBA (Γ := Γ) t).prod X)) := by
  subst hℓ
  have hWn : ∀ a : ℕ, a ≤ sr2lnkremsW nR nJ LO POOL Lm + T → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hW0 : ((sr2lnkremsW nR nJ LO 0 Lm : ℕ) : ℤ) ≤ W := hWn _ (by unfold sr2lnkremsW; omega)
  have gJ : Sr2lnkrexG W S PB D ν (.v lnJ) env nJ 15 :=
    vat h3 v3 (hWn _ (by unfold sr2lnkremsW; omega))
  set TT := sr2lnkrefkT (t * Λ.G * Γ.Kc) FT.wl.length FA.wl.length wm
    (sr2lnkrefkBA (Γ := Γ) t).prod X with hTT
  have hfle : ∀ j0, (if Y.tagIx t (xj j0) = T then sr2lnkremsCol lo nR nJ j0 else 0) ≤
      nR * Lm := fun j0 => by
    split_ifs
    · exact sr2lnkrems_col_le lo nR nJ j0 Lm hle
    · exact Nat.zero_le _
  have hsum : ∑ j0 ∈ range nJ, (if Y.tagIx t (xj j0) = T then sr2lnkremsCol lo nR nJ j0 else 0)
      ≤ nJ * (nR * Lm) := by
    calc _ ≤ ∑ _j0 ∈ range nJ, nR * Lm := sum_le_sum fun j0 _ => hfle j0
      _ = nJ * (nR * Lm) := by simp
  refine (sum (tb := TT + 380 * nR + 255) _ gJ
    (by have := hWn (nJ + 1) (by unfold sr2lnkremsW; omega); push_cast at this ⊢; omega)
    (fun j0 hj0 => ?_) (hWn _ (by unfold sr2lnkremsW; omega))).mono
    (by
      have h50 : TT + 380 * nR + 255 + 50 ≤ TT + 380 * nR + 305 := by omega
      have := Nat.mul_le_mul_left nJ h50
      unfold sr2lnkremsT; omega)
  -- the body at `env ++ [j0]`
  have gPO : Sr2lnkrexG W S PB D ν (.v lPO) (env ++ [j0]) POOL 15 :=
    vat (by simp; omega) (by rw [sr2lnkrexm_getD_left _ h0, v0])
      (hWn _ (by unfold sr2lnkremsW; omega))
  have gj0 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [j0]) j0 15 :=
    vat (by simp) (sr2lnkrexr_getD_last _ _ _ rfl) (hWn _ (by unfold sr2lnkremsW; omega))
  have hXM : X ≤ 16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X := by
    unfold sr2lnkrefkM; omega
  have hxW : ((xj j0 : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (hxX j0 hj0).trans hXM) hWt
  have gx := ldv (add gPO gj0 (hWn _ (by unfold sr2lnkremsW; omega))) (by omega)
    (Or.inl (by omega)) (hpool j0 hj0) hxW
  set e2 := env ++ [j0] ++ [xj j0] with he2
  have l2 : e2.length = env.length + 2 := by simp [he2]
  have H2 : Sr2lnkrexrH Λ W S PB D ν e2 P t Γ.Kc ks := (H.app [j0]).app [xj j0]
  have gtx := ptx HF HA H2 l2 (lx := env.length + 1) (by omega)
    (by rw [he2, sr2lnkrexr_getD_last _ _ _ (by simp)]) (hxX j0 hj0) hWt
  have gT : Sr2lnkrexG W S PB D ν (.v lT) e2 T 15 :=
    vat (by omega) (by rw [he2, sr2lnkrexm_getD_left _ (by simp; omega),
      sr2lnkrexm_getD_left _ h5, v5]) (hWn _ (by omega))
  have gcs := cs (ν := ν) (W := W) (S := S) (PB := PB) (D := D) (env := e2) l2
    (lLO := lLO) (lnR := lnR) (lnJ := lnJ) (lj := env.length) (lo := lo) (Lm := Lm)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [he2, sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ h1, v1])
    (by rw [he2, sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ h2, v2])
    (by rw [he2, sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ h3, v3])
    (by rw [he2, sr2lnkrexm_getD_left _ (by simp), sr2lnkrexr_getD_last _ _ _ rfl]) hj0
    hlo hle hB hS hW0
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) e2 0 10 := c (hWn 0 (by omega))
  have he := eq (p := sr2lnkremsCs (env.length + 2) lLO lnR lnJ env.length) (q := .c 0)
    gtx gT (fun _ => gcs) (fun _ => g0)
  have hl := lett gx he
  refine hl.mono ?_
  have := le_max_left (55 + nR * 380) 10
  have := max_le (show 55 + nR * 380 ≤ 55 + 380 * nR by omega) (show 10 ≤ 55 + 380 * nR by omega)
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: the inside part of the test value (`ModSr2LayNestedKindRamPeAi`)

Prefix `sr2lnkreai`.

* `Sr2lnkreaiK`: the **context bundle** at an environment (levels and values of the global
  quantities, memory facts, word bounds). `Sr2lnkreaiK.app` extends it.
* `sr2lnkreaiE … ℓ`: the inside sum
  `Σ_{κ<nFam} Σ_{j<nI} [T := Tix κ j; m := mass T; w := WN m] Σ_{j'<nI} (j' = j ? 0 : w · Π_β Ei)`.
* **`Sr2lnkrexG.ain`**: its value is `sr2lnkreaiV …`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The global levels of the pe expression (beyond those of `Sr2lnkreceLv` and `Sr2lnkrexrL`). -/
structure Sr2lnkreaiL where
  lnI : ℕ
  lPO : ℕ
  lLO : ℕ
  lnR : ℕ
  lnJ : ℕ
  lC : ℕ
  lr : ℕ
  lP6 : ℕ

/-- The six weight offsets. -/
def sr2lnkreaiO : Sr2lnkrewnO := ⟨0, 1, 2, 3, 4, 5⟩

/-- The mass of tag code `T` (CSR form). -/
def sr2lnkreaiM {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)
    (lo xj : ℕ → ℕ) (nR nJ T : ℕ) : ℕ :=
  ∑ j0 ∈ range nJ, if Y.tagIx t (xj j0) = T then sr2lnkremsCol lo nR nJ j0 else 0

/-- The weight from its exponents. -/
def sr2lnkreaiW (e : ℕ → ℕ) (Q C r m : ℕ) : ℕ :=
  2 ^ e 0 * Q * 2 ^ e 4 * 2 ^ e 5 + 2 ^ e 1 * Q * r * C * 2 ^ e 3 * 2 ^ e 5 +
    2 ^ e 2 * m * C * 2 ^ e 3 * 2 ^ e 4

/-- **The context bundle.** -/
structure Sr2lnkreaiK {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (wm : ℕ)
    (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (P t : ℕ) (V : Sr2lnkreceLv)
    (G : Sr2lnkreaiL) (X CH np K OB rad FR TB : ℕ) (pre T : List ℕ)
    (POOL LO nR nJ Lm : ℕ) (lo xj : ℕ → ℕ) (P6 : ℕ) (e : ℕ → ℕ) (E Q r pp α : ℕ) : Prop where
  hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g
  HF : Sr2lnkretxH Y FT FF FI Λ ks wm
  HA : Sr2lnkrefkH Γ FA Λ ks wm
  H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks
  -- levels
  lnT : V.lnT < env.length
  lnF : V.lnF < env.length
  lnB : V.lnB < env.length
  lpl : V.lpl < env.length
  lFR : V.lFR < env.length
  lp : V.lp < env.length
  lα : V.lα < env.length
  lnI : G.lnI < env.length
  lPO : G.lPO < env.length
  lLO : G.lLO < env.length
  lnR : G.lnR < env.length
  lnJ : G.lnJ < env.length
  lC : G.lC < env.length
  lr : G.lr < env.length
  lP6 : G.lP6 < env.length
  vnT : env.getD V.lnT 0 = Y.nTag t
  vnF : env.getD V.lnF 0 = Y.nFam t
  vnB : env.getD V.lnB 0 = Y.nBlk t
  vpl : env.getD V.lpl 0 = pre.length
  vFR : env.getD V.lFR 0 = FR
  vp : env.getD V.lp 0 = pp
  vα : env.getD V.lα 0 = α
  vnI : env.getD G.lnI 0 = sr2lnktNI Y t
  vPO : env.getD G.lPO 0 = POOL
  vLO : env.getD G.lLO 0 = LO
  vnR : env.getD G.lnR 0 = nR
  vnJ : env.getD G.lnJ 0 = nJ
  vC : env.getD G.lC 0 = Q
  vr : env.getD G.lr 0 = r
  vP6 : env.getD G.lP6 0 = P6
  -- the cell entries
  hFX : Y.nFam t ≤ X
  hIX : sr2lnktNI Y t ≤ X
  hp : pp < np
  hα : α < K
  hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB
  hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH
  hdig : Sr2lcDigitsAt ν FR pre
  hFB : FR + pre.length ≤ PB
  hFS : FR + pre.length ≤ S
  hv : ∀ x ∈ pre, x < rad
  hTB : ∀ y ∈ T, y ≤ TB
  hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W
  hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W
  hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W
  hWO : ((sr2lnklG ent * CH * CH + OB : ℕ) : ℤ) ≤ W
  hWB : (((TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length : ℕ) : ℤ) ≤ W
  -- the mass
  hpool : ∀ j < nJ, ν (POOL + j) = (xj j : ℤ)
  hxX : ∀ j < nJ, xj j ≤ X
  hPB : POOL + nJ ≤ PB
  hPS : POOL + nJ ≤ S
  hlo : ∀ idx ≤ nR * nJ, ν (LO + idx) = (lo idx : ℤ)
  hle : ∀ idx, lo idx ≤ Lm
  hB : LO + nR * nJ < PB
  hS : LO + nR * nJ < S
  hWm : ((sr2lnkremsW nR nJ LO POOL Lm + Y.nTag t : ℕ) : ℤ) ≤ W
  hWt : ((16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X : ℕ) : ℤ) ≤ W
  -- the weight
  hB6 : PB + D ≤ P6
  hS6 : P6 + 5 < S
  hc : ∀ i < 6, ν (P6 + i) = (e i : ℤ)
  hE : ∀ i < 6, e i ≤ E
  hQ : 1 ≤ Q
  hWw : ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) + 1 + P6 +
      15 : ℕ) : ℤ) ≤ W
  -- the sums
  hWs : ((X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 : ℕ) : ℤ) ≤ W

namespace Sr2lnkreaiK

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t : ℕ} {V : Sr2lnkreceLv}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {P6 : ℕ} {e : ℕ → ℕ} {E Q r pp α : ℕ}

theorem app (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) (xs : List ℕ) :
    Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν (env ++ xs) P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α := by
  have L : ∀ {k x : ℕ}, k < env.length → env.getD k 0 = x → (env ++ xs).getD k 0 = x :=
    fun hk h => by rw [sr2lnkrexm_getD_left _ hk, h]
  have A : ∀ {k : ℕ}, k < env.length → k < (env ++ xs).length := fun hk => by simp; omega
  exact { k with
    H := k.H.app xs
    lnT := A k.lnT, lnF := A k.lnF, lnB := A k.lnB, lpl := A k.lpl, lFR := A k.lFR,
    lp := A k.lp, lα := A k.lα, lnI := A k.lnI, lPO := A k.lPO, lLO := A k.lLO,
    lnR := A k.lnR, lnJ := A k.lnJ, lC := A k.lC, lr := A k.lr, lP6 := A k.lP6
    vnT := L k.lnT k.vnT, vnF := L k.lnF k.vnF, vnB := L k.lnB k.vnB, vpl := L k.lpl k.vpl,
    vFR := L k.lFR k.vFR, vp := L k.lp k.vp, vα := L k.lα k.vα, vnI := L k.lnI k.vnI,
    vPO := L k.lPO k.vPO, vLO := L k.lLO k.vLO, vnR := L k.lnR k.vnR, vnJ := L k.lnJ k.vnJ,
    vC := L k.lC k.vC, vr := L k.lr k.vr, vP6 := L k.lP6 k.vP6 }

/-- Changing the local levels of `V`. -/
theorem relv (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) {V' : Sr2lnkreceLv}
    (h : V'.lnT = V.lnT ∧ V'.lnF = V.lnF ∧ V'.lnB = V.lnB ∧ V'.lpl = V.lpl ∧ V'.lFR = V.lFR ∧
      V'.lp = V.lp ∧ V'.lα = V.lα) :
    Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V' G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact { k with
    lnT := by rw [h1]; exact k.lnT, lnF := by rw [h2]; exact k.lnF,
    lnB := by rw [h3]; exact k.lnB, lpl := by rw [h4]; exact k.lpl,
    lFR := by rw [h5]; exact k.lFR, lp := by rw [h6]; exact k.lp, lα := by rw [h7]; exact k.lα,
    vnT := by rw [h1]; exact k.vnT, vnF := by rw [h2]; exact k.vnF,
    vnB := by rw [h3]; exact k.vnB, vpl := by rw [h4]; exact k.vpl,
    vFR := by rw [h5]; exact k.vFR, vp := by rw [h6]; exact k.vp, vα := by rw [h7]; exact k.vα }

end Sr2lnkreaiK

/-! ## The expressions -/

section Exprs

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
  (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
  (CH np K OB rad : ℕ) (T : List ℕ)

/-- Step 1 (environment length `ℓ`; `κ j j'` at `V.lκ V.lj V.lj'`, the weight at `lw`). -/
def sr2lnkreaiE1 (ℓ lw : ℕ) : Sr2lnkrexE :=
  eq (v V.lj') (v V.lj) (c 0)
    (lett (sr2lnkretxE FT FF FI Λ ℓ V.lκ V.lj')
      (mul (v lw) (sr2lnkrekyBP (ℓ + 1) Λ (sr2lnkreceEi FF FI Λ
        (sr2lnkrecpV { V with lTj' := ℓ } (ℓ + 1)) (ℓ + 5) CH np K (sr2lnklG ent) OB rad T
        (sr2lnkreceOinL (Γ := Γ) CH)))))

/-- Step 2 (the mass at `lm`): the weight, then the sum over `j'`. -/
def sr2lnkreaiE2 (ℓ lm : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkrewnE G.lP6 sr2lnkreaiO G.lC G.lC G.lr lm)
    (red .sum (v G.lnI) (c 0)
      (sr2lnkreaiE1 FT FF FI Λ { V with lj' := ℓ + 1 } (Γ := Γ) CH np K OB rad T (ℓ + 2) ℓ))

/-- Step 3: the tag code and the mass of `(κ, j)`. -/
def sr2lnkreaiE3 (ℓ : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkretxE FT FF FI Λ ℓ V.lκ V.lj)
    (lett (sr2lnkremsE FT FA Λ (ℓ + 1) G.lPO G.lLO G.lnR G.lnJ ℓ)
      (sr2lnkreaiE2 FT FF FI Λ { V with lTj := ℓ } G (Γ := Γ) CH np K OB rad T (ℓ + 2) (ℓ + 1)))

/-- **The inside sum** (environment length `ℓ`). -/
def sr2lnkreaiE (ℓ : ℕ) : Sr2lnkrexE :=
  red .sum (v V.lnF) (c 0) (red .sum (v G.lnI) (c 0)
    (sr2lnkreaiE3 FT FF FI FA Λ { V with lκ := ℓ, lj := ℓ + 1 } G (Γ := Γ) CH np K OB rad T
      (ℓ + 2)))

end Exprs

/-- The time of the tag code. -/
def sr2lnkreaiTX {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X : ℕ) : ℕ :=
  sr2lnkretxT (t * Λ.G * Γ.Kc * 2) FT.wl.length FF.wl.length FI.wl.length wm
    (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X

/-- The time of an inside block product. -/
def sr2lnkreaiTP {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CH : ℕ) (T : List ℕ) : ℕ :=
  sr2lnkrekyTB t Λ.G Γ.Kc (sr2lnkreceTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length
    FI.wl.length wm (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X) (sr2lnklG ent) CH
    T.length)

/-- The time of a mass. -/
def sr2lnkreaiTM {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (FT FA : Sr2lnkrexrF)
    (Λ : Sr2lnkrexrL) (wm t X nR nJ : ℕ) : ℕ :=
  sr2lnkremsT nR nJ (sr2lnkrefkT (t * Λ.G * Γ.Kc) FT.wl.length FA.wl.length wm
    (sr2lnkrefkBA (Γ := Γ) t).prod X)

/-- The step times. -/
def sr2lnkreaiT1 (TX TP : ℕ) : ℕ := 92 + TX + TP
def sr2lnkreaiT2 (nI TX TP E : ℕ) : ℕ := sr2lnkrewnT E + 70 + nI * (sr2lnkreaiT1 TX TP + 50)
def sr2lnkreaiT3 (nI TX TP TM E : ℕ) : ℕ := TX + TM + sr2lnkreaiT2 nI TX TP E + 30
def sr2lnkreaiT (nF nI TX TP TM E : ℕ) : ℕ :=
  55 + nF * (55 + nI * (sr2lnkreaiT3 nI TX TP TM E + 50) + 50)

theorem sr2lnkreai_B_mono {a b c d e f Q C r m M : ℕ} (h : m ≤ M) :
    sr2lnkrewnB a b c d e f Q C r m ≤ sr2lnkrewnB a b c d e f Q C r M := by
  unfold sr2lnkrewnB; gcongr

theorem sr2lnkreai_W_le (e : ℕ → ℕ) (Q r m : ℕ) :
    sr2lnkreaiW e Q Q r m ≤ sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r m := by
  unfold sr2lnkreaiW sr2lnkrewnB
  have h1 : 2 ^ e 1 * Q * r * Q * 2 ^ e 3 * 2 ^ e 5 ≤ 2 ^ e 1 * Q * (r + 1) * Q * 2 ^ e 3 * 2 ^ e 5 := by
    gcongr; omega
  have h2 : 2 ^ e 2 * m * Q * 2 ^ e 3 * 2 ^ e 4 ≤ 2 ^ e 2 * (m + 1) * Q * 2 ^ e 3 * 2 ^ e 4 := by
    gcongr; omega
  omega

namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {P t : ℕ}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {P6 : ℕ} {e : ℕ → ℕ} {E Q r pp α : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Step 1.** -/
theorem ai1 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) {ℓ lw κ j j' w : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ)
    (llw : lw < ℓ) (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (vj' : env.getD V.lj' 0 = j') (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vw : env.getD lw 0 = w) (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t)
    (hj' : j' < sr2lnktNI Y t)
    (hw : w ≤ sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm))) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaiE1 FT FF FI Λ V (Γ := Γ) CH np K OB rad T ℓ lw) env
      (if j' = j then 0 else
        w * ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkreaiT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaiTP Y FF FI Λ wm t X CH T)) := by
  subst hℓ
  set Bw := sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) with hBw
  set Pb := (TB + 1) ^ (sr2lnkecBlocks Γ t).length with hPb
  have hX1 : 1 ≤ X := by have := k.hIX; omega
  have hWn : ∀ a : ℕ, a ≤ X * X * X * (Bw * Pb) + X + 2 → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) k.hWs
  have hXXX : ∀ y, y ≤ X * X * X * y := fun y => Nat.le_mul_of_pos_left _ (by positivity)
  have hPb1 : 1 ≤ Pb := Nat.one_le_pow _ _ (by omega)
  have hBP : Bw ≤ Bw * Pb := Nat.le_mul_of_pos_right _ hPb1
  have g1 : Sr2lnkrexG W S PB D ν (.v V.lj') env j' 15 := vat lj' vj' (hWn _ (by
    have := k.hIX; omega))
  have g2 : Sr2lnkrexG W S PB D ν (.v V.lj) env j 15 := vat lj vj (hWn _ (by
    have := k.hIX; omega))
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) env 0 10 := Sr2lnkrexG.c (hWn _ (by omega))
  have gq : ¬ j' = j → Sr2lnkrexG W S PB D ν
      (.lett (sr2lnkretxE FT FF FI Λ env.length V.lκ V.lj')
        (.mul (.v lw) (sr2lnkrekyBP (env.length + 1) Λ (sr2lnkreceEi FF FI Λ
          (sr2lnkrecpV { V with lTj' := env.length } (env.length + 1)) (env.length + 5) CH np K
          (sr2lnklG ent) OB rad T (sr2lnkreceOinL (Γ := Γ) CH))))) env
      (w * ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkreaiTX Y FT FF FI Λ wm t X + sr2lnkreaiTP Y FF FI Λ wm t X CH T + 50) := by
    intro _
    have gT := tix k.hZ k.HF k.H rfl lκ lj' vκ vj' (by have := k.hFX; omega)
      (by have := k.hIX; omega) k.hWv
    have k1 := k.app [sr2lnkreaTix Y t κ j']
    have L : ∀ {a x : ℕ}, a < env.length → env.getD a 0 = x →
        (env ++ [sr2lnkreaTix Y t κ j']).getD a 0 = x := fun ha h => sr2lnkrecp_left _ ha h
    have hl : (env ++ [sr2lnkreaTix Y t κ j']).length = env.length + 1 := by simp
    have gw : Sr2lnkrexG W S PB D ν (.v lw) (env ++ [sr2lnkreaTix Y t κ j']) w 15 :=
      vat (by rw [hl]; omega) (L llw vw) (hWn _ (by have := hXXX (Bw * Pb); omega))
    have gP := pei (V := { V with lTj' := env.length }) k1.hZ k1.HF k1.H hl
      (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
      (by simp only; omega) (by simp only; have := k1.lnT; omega)
      (by simp only; have := k1.lnF; omega) (by simp only; have := k1.lnB; omega)
      (by simp only; have := k1.lpl; omega) (by simp only; have := k1.lFR; omega)
      (by simp only; have := k1.lp; omega) (by simp only; have := k1.lα; omega)
      (L lκ vκ) (L lj vj) (L lj' vj') (L lTj vTj)
      (sr2lnkrexr_getD_last _ _ _ rfl) k1.vnT k1.vnF k1.vnB k1.vpl k1.vFR k1.vp k1.vα hκ
      (by have := k.hFX; omega) (by have := k.hIX; omega) (by have := k.hIX; omega) k.hp k.hα
      k.hOB k.hCH k.hdig k.hFB k.hFS k.hv k.hTB k.hWv k.hWd k.hWk k.hWO k.hWB
    have hpr : ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod ≤
        Pb := by
      refine le_trans (List.prod_le_pow_card _ (TB + 1) fun x hx => ?_) (by rw [List.length_map])
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
      unfold sr2lnkreaEi; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le k.hTB _)
    have h3 : w * ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod
        ≤ X * X * X * (Bw * Pb) := le_trans (Nat.mul_le_mul hw hpr) (hXXX _)
    have gm := mul gw gP (hWn _ (by omega))
    refine (lett gT gm).mono ?_
    unfold sr2lnkreaiTP sr2lnkreaiTX
    omega
  refine (eq g1 g2 (fun _ => g0) gq).mono ?_
  unfold sr2lnkreaiT1
  have := max_le (show 10 ≤ sr2lnkreaiTX Y FT FF FI Λ wm t X +
    sr2lnkreaiTP Y FF FI Λ wm t X CH T + 50 by omega) le_rfl
  omega

theorem sr2lnkreai_get2 (env : List ℕ) (a b : ℕ) :
    (env ++ [a] ++ [b]).getD env.length 0 = a ∧ (env ++ [a] ++ [b]).getD (env.length + 1) 0 = b ∧
      (env ++ [a] ++ [b]).length = env.length + 2 := by
  simp [List.getD_eq_getElem?_getD]

theorem sr2lnkreai_left2 {env : List ℕ} (a b : ℕ) {k x : ℕ} (hk : k < env.length)
    (h : env.getD k 0 = x) : (env ++ [a] ++ [b]).getD k 0 = x := by
  rw [List.append_assoc, sr2lnkrexm_getD_left _ hk, h]

set_option maxHeartbeats 2000000 in
/-- **Step 2**: the weight and the sum over `j'`. -/
theorem ai2 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) {ℓ lm κ j m : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lTj : V.lTj < ℓ)
    (llm : lm < ℓ) (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vm : env.getD lm 0 = m) (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t)
    (hm : m ≤ nJ * (nR * Lm)) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaiE2 FT FF FI Λ V G (Γ := Γ) CH np K OB rad T ℓ lm) env
      (∑ j' ∈ range (sr2lnktNI Y t), if j' = j then 0 else sr2lnkreaiW e Q Q r m *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkreaiT2 (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaiTP Y FF FI Λ wm t X CH T) E) := by
  subst hℓ
  have hX1 : 1 ≤ X := by have := k.hIX; omega
  have hPb1 : 1 ≤ (TB + 1) ^ (sr2lnkecBlocks Γ t).length := Nat.one_le_pow _ _ (by omega)
  have hBm := sr2lnkreai_B_mono (a := e 0) (b := e 1) (c := e 2) (d := e 3) (e := e 4)
    (f := e 5) (Q := Q) (C := Q) (r := r) hm
  have hWm := sr2lnkreai_W_le e Q r m
  have hWs := k.hWs
  have hWn : ∀ a : ℕ, a ≤ X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r
      (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hWs
  have hXXX : ∀ y, y ≤ X * X * X * y := fun y => Nat.le_mul_of_pos_left _ (by positivity)
  -- the weight
  have gw := wn (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (lP := G.lP6)
    (P := P6) (lQ := G.lC) (lC := G.lC) (lr := G.lr) (lm := lm) (Q := Q) (C := Q) (r := r)
    (m := m) (E := E) sr2lnkreaiO k.lP6 k.vP6 k.hB6
    ⟨by show P6 + 0 < S; have := k.hS6; omega, by show P6 + 1 < S; have := k.hS6; omega,
      by show P6 + 2 < S; have := k.hS6; omega, by show P6 + 3 < S; have := k.hS6; omega,
      by show P6 + 4 < S; have := k.hS6; omega, by show P6 + 5 < S; have := k.hS6; omega⟩
    (k.hc 0 (by norm_num)) (k.hc 1 (by norm_num)) (k.hc 2 (by norm_num)) (k.hc 3 (by norm_num))
    (k.hc 4 (by norm_num)) (k.hc 5 (by norm_num))
    ⟨k.hE 0 (by norm_num), k.hE 1 (by norm_num), k.hE 2 (by norm_num), k.hE 3 (by norm_num),
      k.hE 4 (by norm_num), k.hE 5 (by norm_num)⟩
    k.lC k.lC k.lr llm k.vC k.vC k.vr vm k.hQ k.hQ (le_trans (by
      show ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r m + 1 + P6 + 0 + 1 + 2 + 3 +
        4 + 5 : ℕ) : ℤ) ≤ ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r
          (nJ * (nR * Lm)) + 1 + P6 + 15 : ℕ) : ℤ)
      exact_mod_cast (by omega)) k.hWw)
  set w := sr2lnkreaiW e Q Q r m with hw
  have hw' : 2 ^ e 0 * Q * 2 ^ e 4 * 2 ^ e 5 + 2 ^ e 1 * Q * r * Q * 2 ^ e 3 * 2 ^ e 5 +
      2 ^ e 2 * m * Q * 2 ^ e 3 * 2 ^ e 4 = w := rfl
  rw [hw'] at gw
  -- the sum over `j'`
  have k1 := k.app [w]
  have hl1 : (env ++ [w]).length = env.length + 1 := by simp
  have gn : Sr2lnkrexG W S PB D ν (.v G.lnI) (env ++ [w]) (sr2lnktNI Y t) 15 :=
    vat k1.lnI k1.vnI (hWn _ (by have := k.hIX; have := hXXX ((sr2lnkrewnB (e 0) (e 1) (e 2)
      (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length)); omega))
  have hb : ∀ j' < sr2lnktNI Y t, Sr2lnkrexG W S PB D ν
      (sr2lnkreaiE1 FT FF FI Λ { V with lj' := env.length + 1 } (Γ := Γ) CH np K OB rad T
        (env.length + 2) env.length) (env ++ [w] ++ [j'])
      (if j' = j then 0 else w *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkreaiT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaiTP Y FF FI Λ wm t X CH T)) := by
    intro j' hj'
    obtain ⟨e1, e2, e3⟩ := sr2lnkreai_get2 env w j'
    have k2 := ((k.app [w]).app [j']).relv (V' := { V with lj' := env.length + 1 })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ai1 k2 e3 (by simp only; omega) (by simp only; omega) (by simp only; omega)
      (by simp only; omega) (by omega) (sr2lnkreai_left2 _ _ lκ vκ) (sr2lnkreai_left2 _ _ lj vj)
      e2 (sr2lnkreai_left2 _ _ lTj vTj) e1 hκ hj hj' (hWm.trans hBm)
  have hsum : ∑ j' ∈ range (sr2lnktNI Y t), (if j' = j then 0 else w *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod) ≤
      X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length) := by
    refine le_trans (sr2lnkreqb_sum_le _ (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r
      (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length) _ fun j' _ => ?_) ?_
    · split_ifs
      · exact Nat.zero_le _
      · refine Nat.mul_le_mul (hWm.trans hBm) (le_trans (List.prod_le_pow_card _ (TB + 1)
          fun x hx => ?_) (by rw [List.length_map]))
        obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
        unfold sr2lnkreaEi; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le k.hTB _)
    · have h1 : sr2lnktNI Y t ≤ X * X * X := le_trans k.hIX (by
        have : 1 ≤ X * X := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc X = 1 * X := (one_mul _).symm
          _ ≤ (X * X) * X := Nat.mul_le_mul_right _ this)
      exact Nat.mul_le_mul_right _ h1
  have hn1 : ((sr2lnktNI Y t : ℕ) : ℤ) + 1 ≤ W := by
    have h1 := k.hIX
    have h2 := hXXX ((sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length))
    have h3 := hWn (sr2lnktNI Y t + 1) (by omega)
    push_cast at h3
    exact h3
  have gs := sum (tb := sr2lnkreaiT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X)
    (sr2lnkreaiTP Y FF FI Λ wm t X CH T)) _ gn hn1 hb (hWn _ (by omega))
  refine (lett gw gs).mono ?_
  unfold sr2lnkreaiT2
  omega

theorem sr2lnkreai_term_le {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np
      K OB rad FR TB pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) (m κ j j' : ℕ) (hm : m ≤ nJ * (nR * Lm)) :
    (if j' = j then 0 else sr2lnkreaiW e Q Q r m *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod) ≤
      sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length := by
  split_ifs
  · exact Nat.zero_le _
  · refine Nat.mul_le_mul ((sr2lnkreai_W_le e Q r m).trans (sr2lnkreai_B_mono hm))
      (le_trans (List.prod_le_pow_card _ (TB + 1) fun x hx => ?_) (by rw [List.length_map]))
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    unfold sr2lnkreaEi; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le k.hTB _)

set_option maxHeartbeats 2000000 in
/-- **Step 3**: the tag code and the mass. -/
theorem ai3 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) {ℓ κ j : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaiE3 FT FF FI FA Λ V G (Γ := Γ) CH np K OB rad T ℓ) env
      (∑ j' ∈ range (sr2lnktNI Y t), if j' = j then 0 else
        sr2lnkreaiW e Q Q r (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod)
      (sr2lnkreaiT3 (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaiTP Y FF FI Λ wm t X CH T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E) := by
  subst hℓ
  set Tj := sr2lnkreaTix Y t κ j with hTj
  have gT := tix k.hZ k.HF k.H rfl lκ lj vκ vj (by have := k.hFX; omega)
    (by have := k.hIX; omega) k.hWv
  have hTn : Tj < Y.nTag t := sr2lnkec_tagIx_lt Y t _
  have k1 := k.app [Tj]
  have hl1 : (env ++ [Tj]).length = env.length + 1 := by simp
  have v1 : (env ++ [Tj]).getD env.length 0 = Tj := sr2lnkrexr_getD_last _ _ _ rfl
  have gM := ms k.HF k.HA k1.H hl1 (lT := env.length) (hl1 ▸ k1.lPO) (hl1 ▸ k1.lLO)
    (hl1 ▸ k1.lnR) (hl1 ▸ k1.lnJ) (by omega)
    k1.vPO k1.vLO k1.vnR k1.vnJ v1 k.hpool k.hxX k.hPB k.hPS k.hlo k.hle k.hB k.hS
    (le_trans (by exact_mod_cast (show sr2lnkremsW nR nJ LO POOL Lm + Tj ≤
      sr2lnkremsW nR nJ LO POOL Lm + Y.nTag t by omega)) k.hWm) k.hWt
  set M := sr2lnkreaiM Y t lo xj nR nJ Tj with hM
  have hM' : (∑ j0 ∈ range nJ, if Y.tagIx t (xj j0) = Tj then sr2lnkremsCol lo nR nJ j0 else 0)
      = M := rfl
  rw [hM'] at gM
  have hMle : M ≤ nJ * (nR * Lm) := sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
    split_ifs
    · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
    · exact Nat.zero_le _
  obtain ⟨e1, e2, e3⟩ := sr2lnkreai_get2 env Tj M
  have k2 := ((k.app [Tj]).app [M]).relv (V' := { V with lTj := env.length })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 := ai2 k2 e3 (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by omega) (sr2lnkreai_left2 _ _ lκ vκ) (sr2lnkreai_left2 _ _ lj vj) e1 e2 hκ hj hMle
  refine (lett gT (lett gM g2)).mono ?_
  unfold sr2lnkreaiT3 sr2lnkreaiTX sr2lnkreaiTM
  omega

/-- **The inside value.** -/
def sr2lnkreaiV {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)
    (T : List ℕ) (np K OB rad pp α : ℕ) (pre : List ℕ) (e : ℕ → ℕ) (Q r : ℕ) (lo xj : ℕ → ℕ)
    (nR nJ : ℕ) : ℕ :=
  ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t), ∑ j' ∈ range (sr2lnktNI Y t),
    if j' = j then 0 else
      sr2lnkreaiW e Q Q r (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod

set_option maxHeartbeats 2000000 in
/-- **The inside sum.** -/
theorem ain {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) {ℓ : ℕ} (hℓ : env.length = ℓ) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaiE FT FF FI FA Λ V G (Γ := Γ) CH np K OB rad T ℓ) env
      (sr2lnkreaiV Y t T np K OB rad pp α pre e Q r lo xj nR nJ)
      (sr2lnkreaiT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaiTP Y FF FI Λ wm t X CH T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E) := by
  subst hℓ
  set BP := sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
    (TB + 1) ^ (sr2lnkecBlocks Γ t).length with hBP
  have hWn : ∀ a : ℕ, a ≤ X * X * X * BP + X + 2 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) k.hWs
  have hF := k.hFX
  have hI := k.hIX
  -- the bounds
  have hMle : ∀ κ j, sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j) ≤ nJ * (nR * Lm) :=
    fun κ j => sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
      split_ifs
      · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
      · exact Nat.zero_le _
  have b1 : ∀ κ j, ∑ j' ∈ range (sr2lnktNI Y t), (if j' = j then 0 else
      sr2lnkreaiW e Q Q r (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod) ≤
      X * BP := fun κ j => le_trans (sr2lnkreqb_sum_le _ _ _ fun j' _ =>
        sr2lnkreai_term_le k _ κ j j' (hMle κ j)) (Nat.mul_le_mul_right _ hI)
  have b2 : ∀ κ, ∑ j ∈ range (sr2lnktNI Y t), ∑ j' ∈ range (sr2lnktNI Y t), (if j' = j then 0 else
      sr2lnkreaiW e Q Q r (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod) ≤
      X * (X * BP) := fun κ => le_trans (sr2lnkreqb_sum_le _ _ _ fun j _ => b1 κ j)
        (Nat.mul_le_mul_right _ hI)
  have b3 : sr2lnkreaiV Y t T np K OB rad pp α pre e Q r lo xj nR nJ ≤ X * (X * (X * BP)) :=
    le_trans (sr2lnkreqb_sum_le _ _ _ fun κ _ => b2 κ) (Nat.mul_le_mul_right _ hF)
  have e3 : X * (X * (X * BP)) = X * X * X * BP := by ring
  have hX : X ≤ X * X * X * BP + X + 2 := by omega
  -- the sums
  have gF : Sr2lnkrexG W S PB D ν (.v V.lnF) env (Y.nFam t) 15 :=
    vat k.lnF k.vnF (hWn _ (by omega))
  have hmid : ∀ κ < Y.nFam t, Sr2lnkrexG W S PB D ν
      (.red .sum (.v G.lnI) (.c 0) (sr2lnkreaiE3 FT FF FI FA Λ
        { V with lκ := env.length, lj := env.length + 1 } G (Γ := Γ) CH np K OB rad T
        (env.length + 2))) (env ++ [κ])
      (∑ j ∈ range (sr2lnktNI Y t), ∑ j' ∈ range (sr2lnktNI Y t), (if j' = j then 0 else
        sr2lnkreaiW e Q Q r (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEi Y t T np K OB rad pp α pre κ j j')).prod))
      (55 + sr2lnktNI Y t * (sr2lnkreaiT3 (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaiTP Y FF FI Λ wm t X CH T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E + 50))
      := by
    intro κ hκ
    have k1 := k.app [κ]
    have gI : Sr2lnkrexG W S PB D ν (.v G.lnI) (env ++ [κ]) (sr2lnktNI Y t) 15 :=
      vat k1.lnI k1.vnI (hWn _ (by omega))
    have hs := sum (tb := sr2lnkreaiT3 (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
      (sr2lnkreaiTP Y FF FI Λ wm t X CH T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E) _ gI
      (by have := hWn (sr2lnktNI Y t + 1) (by omega); push_cast at this; exact this)
      (fun j hj => by
        obtain ⟨e1, e2, e3⟩ := sr2lnkreai_get2 env κ j
        have k2 := ((k.app [κ]).app [j]).relv
          (V' := { V with lκ := env.length, lj := env.length + 1 })
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ai3 k2 e3 (by simp only; omega) (by simp only; omega) e1 e2 hκ hj)
      (hWn _ (by have := b2 κ; have : X * (X * BP) ≤ X * (X * (X * BP)) :=
        Nat.le_mul_of_pos_left _ (by omega); omega))
    exact hs.mono (by omega)
  have hs := sum (tb := 55 + sr2lnktNI Y t * (sr2lnkreaiT3 (sr2lnktNI Y t)
    (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaiTP Y FF FI Λ wm t X CH T)
    (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E + 50)) _ gF
    (by have := hWn (Y.nFam t + 1) (by omega); push_cast at this; exact this) hmid
    (hWn _ (by have := b3; unfold sr2lnkreaiV at this; omega))
  refine hs.mono ?_
  unfold sr2lnkreaiT
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: the outside part of the test value (`ModSr2LayNestedKindRamPeAo`)

Prefix `sr2lnkreao`.

* `Sr2lnkreaoK`: the extra context of the outside sum (a zero level, `CF`, the `QBF` bounds and
  the word bounds with `Q' = 2^QM`).
* `sr2lnkreaoE … ℓ`: the outside sum
  `Σ_{κ<nFam} Σ_{j<nI} [T := Tix κ j; m := mass T] Σ_{κ'<nFam} (κ' = κ ? 0 :
   [T' := Tix κ' 0; q := QBF κ'; w := WN(2^q, m)] w · Π_β Eo)`.
* **`Sr2lnkrexG.aout`**: its value is `sr2lnkreaoV …`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The extra context of the outside sum.** -/
structure Sr2lnkreaoK {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (Λ : Sr2lnkrexrL) (W : ℤ) (env : List ℕ) (t : ℕ) (lz CH CF OB Bq QM X TB P6 : ℕ)
    (e : ℕ → ℕ) (Q r nR nJ Lm : ℕ) : Prop where
  hlz : lz < env.length
  hvz : env.getD lz 0 = 0
  hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF
  hBq : ∀ g < sr2lnklG ent, Γ.fT g + Y.bW g + (Γ.oT g + Γ.oS g) ≤ Bq
  hWq : ((t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + Bq : ℕ) : ℤ) ≤ W
  hQM : ∀ κ' < Y.nFam t, sr2lnkreaQBF Y t κ' ≤ QM
  hWp : ((2 ^ QM + QM + 1 : ℕ) : ℤ) ≤ W
  hWO : ((sr2lnklG ent * CH * CF + OB : ℕ) : ℤ) ≤ W
  hWw : ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r (nJ * (nR * Lm)) + 1 +
      P6 + 15 : ℕ) : ℤ) ≤ W
  hWs : ((X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r
      (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 : ℕ) : ℤ) ≤ W

theorem Sr2lnkreaoK.app {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
    {Λ : Sr2lnkrexrL} {W : ℤ} {env : List ℕ} {t lz CH CF OB Bq QM X TB P6 : ℕ} {e : ℕ → ℕ}
    {Q r nR nJ Lm : ℕ} (k : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm)
    (xs : List ℕ) : Sr2lnkreaoK Y Λ W (env ++ xs) t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm :=
  { k with hlz := by simp; have := k.hlz; omega
           hvz := by rw [sr2lnkrexm_getD_left _ k.hlz, k.hvz] }

section Exprs

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
  (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
  (lz CH CF np K OB rad : ℕ) (T : List ℕ)

/-- Step 1 (environment length `ℓ`; `κ j κ'` at `V.lκ V.lj V.lj'`, the mass at `lm`). -/
def sr2lnkreaoE1 (ℓ lm : ℕ) : Sr2lnkrexE :=
  eq (v V.lj') (v V.lκ) (c 0)
    (lett (sr2lnkretxE FT FF FI Λ ℓ V.lj' lz)
      (lett (sr2lnkreqbQE Y FF Λ V (ℓ + 1) CF)
        (lett (pow2 (v (ℓ + 1)))
          (lett (sr2lnkrewnE G.lP6 sr2lnkreaiO (ℓ + 2) G.lC G.lr lm)
            (mul (v (ℓ + 3)) (sr2lnkrekyBP (ℓ + 4) Λ (sr2lnkrecxEo FF FI Λ
              (sr2lnkrecpV { V with lTj' := ℓ } (ℓ + 4)) (ℓ + 8) CH CF np K (sr2lnklG ent) OB rad
              T (sr2lnkreceOoutL Y CH CF))))))))

/-- Step 2: the sum over `κ'`. -/
def sr2lnkreaoE2 (ℓ lm : ℕ) : Sr2lnkrexE :=
  red .sum (v V.lnF) (c 0)
    (sr2lnkreaoE1 Y FT FF FI Λ { V with lj' := ℓ } G lz CH CF np K OB rad T (ℓ + 1) lm)

/-- Step 3: the tag code and the mass of `(κ, j)`. -/
def sr2lnkreaoE3 (ℓ : ℕ) : Sr2lnkrexE :=
  lett (sr2lnkretxE FT FF FI Λ ℓ V.lκ V.lj)
    (lett (sr2lnkremsE FT FA Λ (ℓ + 1) G.lPO G.lLO G.lnR G.lnJ ℓ)
      (sr2lnkreaoE2 Y FT FF FI Λ { V with lTj := ℓ } G lz CH CF np K OB rad T (ℓ + 2) (ℓ + 1)))

/-- **The outside sum** (environment length `ℓ`). -/
def sr2lnkreaoE (ℓ : ℕ) : Sr2lnkrexE :=
  red .sum (v V.lnF) (c 0) (red .sum (v G.lnI) (c 0)
    (sr2lnkreaoE3 Y FT FF FI FA Λ { V with lκ := ℓ, lj := ℓ + 1 } G lz CH CF np K OB rad T
      (ℓ + 2)))

end Exprs

/-- The time of an outside block product. -/
def sr2lnkreaoTP {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FF FI : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CH CF : ℕ) (T : List ℕ) : ℕ :=
  sr2lnkrekyTB t Λ.G Γ.Kc (sr2lnkrecxTE (sr2lnkretxTv (t * Λ.G * Γ.Kc * 2) FF.wl.length
    FI.wl.length wm (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X)
    (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm)
    (sr2lnklG ent) CH CF T.length)

/-- The time of a `QBF`. -/
def sr2lnkreaoTQ {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FF : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CF : ℕ) : ℕ :=
  sr2lnkrekyTB t Λ.G Γ.Kc (Sr2lnkrexG.sr2lnkreqbTQ (sr2lnklG ent) CF
    (sr2lnkrexeTDL X (sr2lnkretxBF Y t).prod (t * Λ.G * Γ.Kc * 2) FF.wl.length wm))

/-- The step times. -/
def sr2lnkreaoT1 (TX TQ TP QM E : ℕ) : ℕ := 230 + TX + TQ + 30 * QM + sr2lnkrewnT E + TP
def sr2lnkreaoT3 (nF TX TQ TP TM QM E : ℕ) : ℕ :=
  TX + TM + 55 + nF * (sr2lnkreaoT1 TX TQ TP QM E + 50) + 30
def sr2lnkreaoT (nF nI TX TQ TP TM QM E : ℕ) : ℕ :=
  55 + nF * (55 + nI * (sr2lnkreaoT3 nF TX TQ TP TM QM E + 50) + 50)

theorem sr2lnkreao_W_le (e : ℕ → ℕ) (Q C r m : ℕ) :
    sr2lnkreaiW e Q C r m ≤ sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q C r m := by
  unfold sr2lnkreaiW sr2lnkrewnB
  have h1 : 2 ^ e 1 * Q * r * C * 2 ^ e 3 * 2 ^ e 5 ≤ 2 ^ e 1 * Q * (r + 1) * C * 2 ^ e 3 * 2 ^ e 5 := by
    gcongr; omega
  have h2 : 2 ^ e 2 * m * C * 2 ^ e 3 * 2 ^ e 4 ≤ 2 ^ e 2 * (m + 1) * C * 2 ^ e 3 * 2 ^ e 4 := by
    gcongr; omega
  omega

theorem sr2lnkreao_B_mono {a b c d e f Q Q' C r m M : ℕ} (hQ : Q ≤ Q') (h : m ≤ M) :
    sr2lnkrewnB a b c d e f Q C r m ≤ sr2lnkrewnB a b c d e f Q' C r M := by
  unfold sr2lnkrewnB; gcongr


theorem sr2lnkreao_left {env : List ℕ} (xs : List ℕ) {k x : ℕ} (hk : k < env.length)
    (h : env.getD k 0 = x) : (env ++ xs).getD k 0 = x := by
  rw [sr2lnkrexm_getD_left _ hk, h]

namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {P t : ℕ}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {P6 : ℕ} {e : ℕ → ℕ} {E Q r pp α : ℕ}
  {lz CF Bq QM : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Step 1.** -/
theorem ao1 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) {ℓ lm κ j κ' m : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lj' : V.lj' < ℓ) (lTj : V.lTj < ℓ)
    (llm : lm < ℓ) (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (vj' : env.getD V.lj' 0 = κ') (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vm : env.getD lm 0 = m) (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t)
    (hκ' : κ' < Y.nFam t) (hm : m ≤ nJ * (nR * Lm)) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaoE1 Y FT FF FI Λ V G lz CH CF np K OB rad T ℓ lm) env
      (if κ' = κ then 0 else sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r m *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod)
      (sr2lnkreaoT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaoTQ Y FF Λ wm t X CF)
        (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T) QM E) := by
  subst hℓ
  have hX1 : 1 ≤ X := by have := k.hIX; omega
  have hPb1 : 1 ≤ (TB + 1) ^ (sr2lnkecBlocks Γ t).length := Nat.one_le_pow _ _ (by omega)
  have hWs := ko.hWs
  have hWn : ∀ a : ℕ, a ≤ X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
      Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hWs
  have hXXX : ∀ y, y ≤ X * X * X * y := fun y => Nat.le_mul_of_pos_left _ (by positivity)
  have g1 : Sr2lnkrexG W S PB D ν (.v V.lj') env κ' 15 := vat lj' vj' (hWn _ (by
    have := k.hFX; have := hXXX (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
      Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length); omega))
  have g2 : Sr2lnkrexG W S PB D ν (.v V.lκ) env κ 15 := vat lκ vκ (hWn _ (by
    have := k.hFX; have := hXXX (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
      Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length); omega))
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) env 0 10 := Sr2lnkrexG.c (hWn _ (by omega))
  -- the chain
  set Tj' := sr2lnkreaTix Y t κ' 0 with hTj'
  set q := sr2lnkreaQBF Y t κ' with hq
  have hqM : q ≤ QM := ko.hQM κ' hκ'
  have h2q : 2 ^ q ≤ 2 ^ QM := Nat.pow_le_pow_right (by norm_num) hqM
  set w := sr2lnkreaiW e (2 ^ q) Q r m with hw
  have hwB : w ≤ sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r (nJ * (nR * Lm)) :=
    (sr2lnkreao_W_le e _ Q r m).trans (sr2lnkreao_B_mono h2q hm)
  have gT := tix k.hZ k.HF k.H rfl lj' ko.hlz vj' ko.hvz (by have := k.hFX; omega)
    (Nat.zero_le _) k.hWv
  have hl1 : (env ++ [Tj']).length = env.length + 1 := by simp
  have gQ := qbf k.HF (k.app [Tj']).H hl1 V (hl1 ▸ (by omega : V.lj' < env.length + 1))
    (sr2lnkreao_left _ lj' vj') (by have := k.hFX; omega : κ' ≤ X) ko.hCF ko.hBq k.hWv
    (le_trans (by exact_mod_cast (show t * Λ.G * Γ.Kc * 2 + Λ.G + 4 ≤ Y.nBlk t * (Y.nTag t +
      Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length + rad + np + K + 4 by omega)) k.hWd)
    ko.hWq
  have hl2 : (env ++ [Tj'] ++ [q]).length = env.length + 2 := by simp
  have hq3 : q ≤ 2 ^ QM + QM + 1 := le_trans hqM (Nat.le_add_right_of_le (Nat.le_add_left _ _))
  have hqW : ((q : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hq3) ko.hWp
  have gq : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (env ++ [Tj'] ++ [q]) q 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ (by simp)) hqW
  have gp := pow2 gq (le_trans (by exact_mod_cast (show 2 ^ q + q + 1 ≤ 2 ^ QM + QM + 1 by
    have := hqM; omega)) ko.hWp)
  -- the weight
  set e3 := env ++ [Tj'] ++ [q] ++ [2 ^ q] with he3
  have hl3 : e3.length = env.length + 3 := by simp [he3]
  have k3 := k.app [Tj', q, 2 ^ q]
  have ee3 : env ++ [Tj', q, 2 ^ q] = e3 := by simp [he3]
  rw [ee3] at k3
  have gw := wn (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (lP := G.lP6)
    (P := P6) (lQ := env.length + 2) (lC := G.lC) (lr := G.lr) (lm := lm) (Q := 2 ^ q) (C := Q)
    (r := r) (m := m) (E := E) sr2lnkreaiO k3.lP6 k3.vP6 k.hB6
    ⟨by show P6 + 0 < S; have := k.hS6; omega, by show P6 + 1 < S; have := k.hS6; omega,
      by show P6 + 2 < S; have := k.hS6; omega, by show P6 + 3 < S; have := k.hS6; omega,
      by show P6 + 4 < S; have := k.hS6; omega, by show P6 + 5 < S; have := k.hS6; omega⟩
    (k.hc 0 (by norm_num)) (k.hc 1 (by norm_num)) (k.hc 2 (by norm_num)) (k.hc 3 (by norm_num))
    (k.hc 4 (by norm_num)) (k.hc 5 (by norm_num))
    ⟨k.hE 0 (by norm_num), k.hE 1 (by norm_num), k.hE 2 (by norm_num), k.hE 3 (by norm_num),
      k.hE 4 (by norm_num), k.hE 5 (by norm_num)⟩
    (by omega) k3.lC k3.lr (by omega)
    (sr2lnkrexr_getD_last _ _ _ (by simp)) k3.vC k3.vr
    (ee3 ▸ sr2lnkreao_left [Tj', q, 2 ^ q] llm vm) Nat.one_le_two_pow k.hQ
    (le_trans (by
      show ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ q) Q r m + 1 + P6 + 0 + 1 +
        2 + 3 + 4 + 5 : ℕ) : ℤ) ≤ ((2 * sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
          Q r (nJ * (nR * Lm)) + 1 + P6 + 15 : ℕ) : ℤ)
      have := sr2lnkreao_B_mono (a := e 0) (b := e 1) (c := e 2) (d := e 3) (e := e 4)
        (f := e 5) (C := Q) (r := r) h2q hm
      exact_mod_cast (by omega)) ko.hWw)
  have hw' : 2 ^ e 0 * 2 ^ q * 2 ^ e 4 * 2 ^ e 5 + 2 ^ e 1 * 2 ^ q * r * Q * 2 ^ e 3 * 2 ^ e 5 +
      2 ^ e 2 * m * Q * 2 ^ e 3 * 2 ^ e 4 = w := rfl
  rw [hw'] at gw
  -- the block product
  set e4 := e3 ++ [w] with he4
  have hl4 : e4.length = env.length + 4 := by simp [he4, hl3]
  have ee4 : env ++ [Tj', q, 2 ^ q, w] = e4 := by simp [he4, he3]
  have k4 := k.app [Tj', q, 2 ^ q, w]
  rw [ee4] at k4
  have L4 : ∀ {a x : ℕ}, a < env.length → env.getD a 0 = x → e4.getD a 0 = x := fun ha h => by
    rw [← ee4]; exact sr2lnkreao_left _ ha h
  have gwv : Sr2lnkrexG W S PB D ν (.v (env.length + 3)) e4 w 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ (by simp [hl3])) (hWn _ (by
      have := hXXX (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
        Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length)
      have := Nat.le_mul_of_pos_right (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM)
        Q r (nJ * (nR * Lm))) hPb1
      omega))
  have vT4 : e4.getD env.length 0 = Tj' := by
    rw [← ee4]; simp [List.getD_eq_getElem?_getD]
  have gP := peo (V := { V with lTj' := env.length }) k4.hZ k4.HF k4.H hl4
    (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; have := k.lnT; omega)
    (by simp only; have := k.lnF; omega) (by simp only; have := k.lnB; omega)
    (by simp only; have := k.lpl; omega) (by simp only; have := k.lFR; omega)
    (by simp only; have := k.lp; omega) (by simp only; have := k.lα; omega)
    (L4 lκ vκ) (L4 lj vj) (L4 lj' vj') (L4 lTj vTj) vT4 k4.vnT k4.vnF k4.vnB k4.vpl k4.vFR
    k4.vp k4.vα hκ hκ' (by have := k.hFX; omega) (by have := k.hIX; omega)
    (by have := k.hFX; omega) k.hp k.hα k.hOB k.hCH ko.hCF k.hdig k.hFB k.hFS k.hv k.hTB
    k.hWv k.hWd k.hWk ko.hWO k.hWB
  have hpr : ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod ≤
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length := by
    refine le_trans (List.prod_le_pow_card _ (TB + 1) fun x hx => ?_) (by rw [List.length_map])
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    unfold sr2lnkreaEo; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le k.hTB _)
  have h3 : w * ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod
      ≤ X * X * X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length) :=
    le_trans (Nat.mul_le_mul hwB hpr) (hXXX _)
  have gm := mul gwv gP (hWn _ (by omega))
  have gq' : ¬ κ' = κ → Sr2lnkrexG W S PB D ν
      (.lett (sr2lnkretxE FT FF FI Λ env.length V.lj' lz)
        (.lett (sr2lnkreqbQE Y FF Λ V (env.length + 1) CF)
          (.lett (.pow2 (.v (env.length + 1)))
            (.lett (sr2lnkrewnE G.lP6 sr2lnkreaiO (env.length + 2) G.lC G.lr lm)
              (.mul (.v (env.length + 3)) (sr2lnkrekyBP (env.length + 4) Λ (sr2lnkrecxEo FF FI Λ
                (sr2lnkrecpV { V with lTj' := env.length } (env.length + 4)) (env.length + 8) CH
                CF np K (sr2lnklG ent) OB rad T (sr2lnkreceOoutL Y CH CF)))))))) env
      (w * ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod)
      (sr2lnkreaiTX Y FT FF FI Λ wm t X + sr2lnkreaoTQ Y FF Λ wm t X CF + 30 * QM +
        sr2lnkrewnT E + sr2lnkreaoTP Y FF FI Λ wm t X CH CF T + 180) := by
    intro _
    have hc4 := lett gw gm
    refine (lett gT (lett gQ (lett gp hc4))).mono ?_
    unfold sr2lnkreaiTX sr2lnkreaoTQ sr2lnkreaoTP
    omega
  refine (eq g1 g2 (fun _ => g0) gq').mono ?_
  unfold sr2lnkreaoT1
  have := max_le (show 10 ≤ sr2lnkreaiTX Y FT FF FI Λ wm t X + sr2lnkreaoTQ Y FF Λ wm t X CF +
    30 * QM + sr2lnkrewnT E + sr2lnkreaoTP Y FF FI Λ wm t X CH CF T + 180 by omega) le_rfl
  omega

theorem sr2lnkreao_term_le {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) (m κ j κ' : ℕ)
    (hκ' : κ' < Y.nFam t) (hm : m ≤ nJ * (nR * Lm)) :
    (if κ' = κ then 0 else sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r m *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod) ≤
      sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length := by
  split_ifs
  · exact Nat.zero_le _
  · refine Nat.mul_le_mul ((sr2lnkreao_W_le e _ Q r m).trans (sr2lnkreao_B_mono
      (Nat.pow_le_pow_right (by norm_num) (ko.hQM κ' hκ')) hm))
      (le_trans (List.prod_le_pow_card _ (TB + 1) fun x hx => ?_) (by rw [List.length_map]))
    obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx
    unfold sr2lnkreaEo; exact Nat.le_succ_of_le (sr2lnkrecp_getD_le k.hTB _)

set_option maxHeartbeats 2000000 in
/-- **Step 2**: the sum over `κ'`. -/
theorem ao2 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) {ℓ lm κ j m : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ) (lTj : V.lTj < ℓ)
    (llm : lm < ℓ) (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (vTj : env.getD V.lTj 0 = sr2lnkreaTix Y t κ j)
    (vm : env.getD lm 0 = m) (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t)
    (hm : m ≤ nJ * (nR * Lm)) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaoE2 Y FT FF FI Λ V G lz CH CF np K OB rad T ℓ lm) env
      (∑ κ' ∈ range (Y.nFam t), if κ' = κ then 0 else
        sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r m *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod)
      (55 + Y.nFam t * (sr2lnkreaoT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T) QM E + 50)) := by
  subst hℓ
  set BP := sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r (nJ * (nR * Lm)) *
    (TB + 1) ^ (sr2lnkecBlocks Γ t).length with hBP
  have hWn : ∀ a : ℕ, a ≤ X * X * X * BP + X + 2 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) ko.hWs
  have hF := k.hFX
  have hX3 : X ≤ X * X * X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · calc X = 1 * 1 * X := by ring
        _ ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul h h) le_rfl
  have b1 : ∑ κ' ∈ range (Y.nFam t), (if κ' = κ then 0 else
      sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r m *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod) ≤
      X * X * X * BP := le_trans (sr2lnkreqb_sum_le _ _ _ fun κ' hκ' =>
        sr2lnkreao_term_le k ko m κ j κ' hκ' hm) (Nat.mul_le_mul_right _ (hF.trans hX3))
  have gF : Sr2lnkrexG W S PB D ν (.v V.lnF) env (Y.nFam t) 15 :=
    vat k.lnF k.vnF (hWn _ (by omega))
  have hs := sum (tb := sr2lnkreaoT1 (sr2lnkreaiTX Y FT FF FI Λ wm t X)
    (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T) QM E) _ gF
    (by have := hWn (Y.nFam t + 1) (by omega); push_cast at this; exact this)
    (fun κ' hκ' => by
      have k1 := (k.app [κ']).relv (V' := { V with lj' := env.length })
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hl : (env ++ [κ']).length = env.length + 1 := by simp
      exact ao1 k1 (ko.app [κ']) hl (by simp only; omega) (by simp only; omega)
        (by simp only; omega) (by simp only; omega) (by omega) (sr2lnkreao_left _ lκ vκ)
        (sr2lnkreao_left _ lj vj) (sr2lnkrexr_getD_last _ _ _ rfl) (sr2lnkreao_left _ lTj vTj)
        (sr2lnkreao_left _ llm vm) hκ hj hκ' hm)
    (hWn _ (by omega))
  exact hs.mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **Step 3**: the tag code and the mass. -/
theorem ao3 {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) {ℓ κ j : ℕ}
    (hℓ : env.length = ℓ) (lκ : V.lκ < ℓ) (lj : V.lj < ℓ)
    (vκ : env.getD V.lκ 0 = κ) (vj : env.getD V.lj 0 = j)
    (hκ : κ < Y.nFam t) (hj : j < sr2lnktNI Y t) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaoE3 Y FT FF FI FA Λ V G lz CH CF np K OB rad T ℓ) env
      (∑ κ' ∈ range (Y.nFam t), if κ' = κ then 0 else
        sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r
          (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod)
      (sr2lnkreaoT3 (Y.nFam t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
        (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E) := by
  subst hℓ
  set Tj := sr2lnkreaTix Y t κ j with hTj
  have gT := tix k.hZ k.HF k.H rfl lκ lj vκ vj (by have := k.hFX; omega)
    (by have := k.hIX; omega) k.hWv
  have hTn : Tj < Y.nTag t := sr2lnkec_tagIx_lt Y t _
  have k1 := k.app [Tj]
  have hl1 : (env ++ [Tj]).length = env.length + 1 := by simp
  have v1 : (env ++ [Tj]).getD env.length 0 = Tj := sr2lnkrexr_getD_last _ _ _ rfl
  have gM := ms k.HF k.HA k1.H hl1 (lT := env.length) (hl1 ▸ k1.lPO) (hl1 ▸ k1.lLO)
    (hl1 ▸ k1.lnR) (hl1 ▸ k1.lnJ) (by omega)
    k1.vPO k1.vLO k1.vnR k1.vnJ v1 k.hpool k.hxX k.hPB k.hPS k.hlo k.hle k.hB k.hS
    (le_trans (by exact_mod_cast (show sr2lnkremsW nR nJ LO POOL Lm + Tj ≤
      sr2lnkremsW nR nJ LO POOL Lm + Y.nTag t by omega)) k.hWm) k.hWt
  set M := sr2lnkreaiM Y t lo xj nR nJ Tj with hM
  have hM' : (∑ j0 ∈ range nJ, if Y.tagIx t (xj j0) = Tj then sr2lnkremsCol lo nR nJ j0 else 0)
      = M := rfl
  rw [hM'] at gM
  have hMle : M ≤ nJ * (nR * Lm) := sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
    split_ifs
    · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
    · exact Nat.zero_le _
  obtain ⟨e1, e2, e3⟩ := sr2lnkreai_get2 env Tj M
  have k2 := ((k.app [Tj]).app [M]).relv (V' := { V with lTj := env.length })
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g2 := ao2 k2 ((ko.app [Tj]).app [M]) e3 (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by omega) (sr2lnkreai_left2 _ _ lκ vκ) (sr2lnkreai_left2 _ _ lj vj)
    e1 e2 hκ hj hMle
  refine (lett gT (lett gM g2)).mono ?_
  unfold sr2lnkreaoT3 sr2lnkreaiTX sr2lnkreaiTM
  omega

/-- **The outside value.** -/
def sr2lnkreaoV {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)
    (T : List ℕ) (np K OB rad pp α : ℕ) (pre : List ℕ) (e : ℕ → ℕ) (Q r : ℕ) (lo xj : ℕ → ℕ)
    (nR nJ : ℕ) : ℕ :=
  ∑ κ ∈ range (Y.nFam t), ∑ j ∈ range (sr2lnktNI Y t), ∑ κ' ∈ range (Y.nFam t),
    if κ' = κ then 0 else
      sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r
        (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod

set_option maxHeartbeats 2000000 in
/-- **The outside sum.** -/
theorem aout {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) {ℓ : ℕ}
    (hℓ : env.length = ℓ) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaoE Y FT FF FI FA Λ V G lz CH CF np K OB rad T ℓ) env
      (sr2lnkreaoV Y t T np K OB rad pp α pre e Q r lo xj nR nJ)
      (sr2lnkreaoT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
        (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E) := by
  subst hℓ
  set BP := sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r (nJ * (nR * Lm)) *
    (TB + 1) ^ (sr2lnkecBlocks Γ t).length with hBP
  have hWn : ∀ a : ℕ, a ≤ X * X * X * BP + X + 2 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) ko.hWs
  have hF := k.hFX
  have hI := k.hIX
  have hMle : ∀ κ j, sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j) ≤ nJ * (nR * Lm) :=
    fun κ j => sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
      split_ifs
      · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
      · exact Nat.zero_le _
  have b1 : ∀ κ j, ∑ κ' ∈ range (Y.nFam t), (if κ' = κ then 0 else
      sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r
        (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod) ≤
      X * BP := fun κ j => le_trans (sr2lnkreqb_sum_le _ _ _ fun κ' hκ' =>
        sr2lnkreao_term_le k ko _ κ j κ' hκ' (hMle κ j))
        (Nat.mul_le_mul_right _ hF)
  have b2 : ∀ κ, ∑ j ∈ range (sr2lnktNI Y t), ∑ κ' ∈ range (Y.nFam t), (if κ' = κ then 0 else
      sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r
        (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
      ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod) ≤
      X * (X * BP) := fun κ => le_trans (sr2lnkreqb_sum_le _ _ _ fun j _ => b1 κ j)
        (Nat.mul_le_mul_right _ hI)
  have b3 : sr2lnkreaoV Y t T np K OB rad pp α pre e Q r lo xj nR nJ ≤ X * (X * (X * BP)) :=
    le_trans (sr2lnkreqb_sum_le _ _ _ fun κ _ => b2 κ) (Nat.mul_le_mul_right _ hF)
  have e3 : X * (X * (X * BP)) = X * X * X * BP := by ring
  have gF : Sr2lnkrexG W S PB D ν (.v V.lnF) env (Y.nFam t) 15 :=
    vat k.lnF k.vnF (hWn _ (by omega))
  have hmid : ∀ κ < Y.nFam t, Sr2lnkrexG W S PB D ν
      (.red .sum (.v G.lnI) (.c 0) (sr2lnkreaoE3 Y FT FF FI FA Λ
        { V with lκ := env.length, lj := env.length + 1 } G lz CH CF np K OB rad T
        (env.length + 2))) (env ++ [κ])
      (∑ j ∈ range (sr2lnktNI Y t), ∑ κ' ∈ range (Y.nFam t), (if κ' = κ then 0 else
        sr2lnkreaiW e (2 ^ sr2lnkreaQBF Y t κ') Q r
          (sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j)) *
        ((sr2lnkecBlocks Γ t).map (sr2lnkreaEo Y t T np K OB rad pp α pre κ j κ')).prod))
      (55 + sr2lnktNI Y t * (sr2lnkreaoT3 (Y.nFam t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
        (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
        (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E + 50)) := by
    intro κ hκ
    have k1 := k.app [κ]
    have gI : Sr2lnkrexG W S PB D ν (.v G.lnI) (env ++ [κ]) (sr2lnktNI Y t) 15 :=
      vat k1.lnI k1.vnI (hWn _ (by omega))
    have hs := sum (tb := sr2lnkreaoT3 (Y.nFam t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
      (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
      (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E) _ gI
      (by have := hWn (sr2lnktNI Y t + 1) (by omega); push_cast at this; exact this)
      (fun j hj => by
        obtain ⟨e1, e2, e3⟩ := sr2lnkreai_get2 env κ j
        have k2 := ((k.app [κ]).app [j]).relv
          (V' := { V with lκ := env.length, lj := env.length + 1 })
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ao3 k2 ((ko.app [κ]).app [j]) e3 (by simp only; omega) (by simp only; omega)
          e1 e2 hκ hj)
      (hWn _ (by have := b2 κ; have : X * (X * BP) ≤ X * (X * (X * BP)) :=
        Nat.le_mul_of_pos_left _ (by omega); omega))
    exact hs.mono (by omega)
  have hs := sum (tb := 55 + sr2lnktNI Y t * (sr2lnkreaoT3 (Y.nFam t)
    (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaoTQ Y FF Λ wm t X CF)
    (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E +
    50)) _ gF
    (by have := hWn (Y.nFam t + 1) (by omega); push_cast at this; exact this) hmid
    (hWn _ (by have := b3; unfold sr2lnkreaoV at this; omega))
  refine hs.mono ?_
  unfold sr2lnkreaoT
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: the test value `A` as an expression (`ModSr2LayNestedKindRamPeAa`)

Prefix `sr2lnkreaa`.

* **`sr2lnkreaa_A`** (math): `[0 = p]·sr2lnkreaiV + [pOut = p]·sr2lnkreaoV = sr2lnkreaA … 0 pOut …`
  when the weight exponents are `sr2lnkrewxE` (the param cells, `sr2lnkrewx_cell`), `Q = 2^Pc`,
  `r = numR / PV + 1`, and `lo`/`xj` are the CSR offsets / pool words.
* `sr2lnkreaaE … pOut ℓ`: `[0 = p]·IN + [pOut = p]·OUT`. Rule **`Sr2lnkrexG.aa`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section Math

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- The weight numerator from the six exponents. -/
theorem sr2lnkreaa_WN (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) {p : ℕ}
    {e : ℕ → ℕ} (he : ∀ i < 6, e i = sr2lnkrewxE S L N es p i) (q pc r m : ℕ) :
    sr2lnkrctWN S L N es p q pc r m = sr2lnkreaiW e (2 ^ q) (2 ^ pc) r m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lnkrewx_E_def S L N es p
  rw [sr2lnkrewn_WN S L N es (h1.trans (he 0 (by norm_num)).symm)
    (h2.trans (he 1 (by norm_num)).symm) (h3.trans (he 2 (by norm_num)).symm)
    (h4.trans (he 3 (by norm_num)).symm) (h5.trans (he 4 (by norm_num)).symm)
    (h6.trans (he 5 (by norm_num)).symm)]
  rfl

/-- **The test value from the two sums.** -/
theorem sr2lnkreaa_A (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (lo xj : ℕ → ℕ)
    (hlo : ∀ (r : Fin numR) (j : Fin numJ),
      (inst.L r j).card = lo (r.val * numJ + j.val + 1) - lo (r.val * numJ + j.val))
    (hxj : ∀ j : Fin numJ, xj j.val = (π j).val) {p : ℕ} {e : ℕ → ℕ}
    (he : ∀ i < 6, e i = sr2lnkrewxE S L N es p i) (T : List ℕ) (np K OB pOut rad α : ℕ)
    (pre : List ℕ) :
    (if 0 = p then Sr2lnkrexG.sr2lnkreaiV Y t T np K OB rad p α pre e (2 ^ sr2lnkbrPc Γ t)
        (numR / Γ.PV t + 1) lo xj numR numJ else 0) +
      (if pOut = p then Sr2lnkrexG.sr2lnkreaoV Y t T np K OB rad p α pre e (2 ^ sr2lnkbrPc Γ t)
        (numR / Γ.PV t + 1) lo xj numR numJ else 0) =
      sr2lnkreaA Y t S L N es inst π T np K OB 0 pOut rad p α pre := by
  have hM := sr2lnkrems_mass (Y := Y) (t := t) hZ inst π lo hlo xj hxj
  unfold sr2lnkreaA Sr2lnkrexG.sr2lnkreaiV Sr2lnkrexG.sr2lnkreaoV
  congr 1
  · split_ifs
    · refine sum_congr rfl fun κ _ => sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
      refine sum_congr rfl fun j' _ => ?_
      rw [sr2lnkreaa_WN S L N es he, hM]
      by_cases h : j' = j
      · rw [if_pos h, if_neg (not_not.2 h)]
      · rw [if_neg h, if_pos h]; rfl
    · rfl
  · split_ifs
    · refine sum_congr rfl fun κ _ => sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
      refine sum_congr rfl fun κ' _ => ?_
      rw [sr2lnkreaa_WN S L N es he, hM]
      by_cases h : κ' = κ
      · rw [if_pos h, if_neg (not_not.2 h)]
      · rw [if_neg h, if_pos h]; rfl
    · rfl

end Math

/-- **The test value expression** (environment length `ℓ`). -/
def sr2lnkreaaE {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
    (lz CH CF np K OB rad : ℕ) (T : List ℕ) (pOut ℓ : ℕ) : Sr2lnkrexE :=
  add (eq (c 0) (v V.lp) (sr2lnkreaiE FT FF FI FA Λ V G (Γ := Γ) CH np K OB rad T ℓ) (c 0))
    (eq (c pOut) (v V.lp) (sr2lnkreaoE Y FT FF FI FA Λ V G lz CH CF np K OB rad T ℓ) (c 0))

namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {P t : ℕ}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {P6 : ℕ} {e : ℕ → ℕ} {E Q r pp α : ℕ}
  {lz CF Bq QM : ℕ}

theorem sr2lnkreaa_in_le {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α) :
    sr2lnkreaiV Y t T np K OB rad pp α pre e Q r lo xj nR nJ ≤
      X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) := by
  have hMle : ∀ κ j, sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j) ≤ nJ * (nR * Lm) :=
    fun κ j => sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
      split_ifs
      · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
      · exact Nat.zero_le _
  refine le_trans (sr2lnkreqb_sum_le _ _ _ fun κ _ => le_trans (sr2lnkreqb_sum_le _ _ _ fun j _ =>
    le_trans (sr2lnkreqb_sum_le _ _ _ fun j' _ => sr2lnkreai_term_le k _ κ j j' (hMle κ j))
      (Nat.mul_le_mul_right _ k.hIX)) (Nat.mul_le_mul_right _ k.hIX))
    (Nat.mul_le_mul_right _ k.hFX)

theorem sr2lnkreaa_out_le {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) :
    sr2lnkreaoV Y t T np K OB rad pp α pre e Q r lo xj nR nJ ≤
      X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) := by
  have hMle : ∀ κ j, sr2lnkreaiM Y t lo xj nR nJ (sr2lnkreaTix Y t κ j) ≤ nJ * (nR * Lm) :=
    fun κ j => sr2lnkreqb_sum_le _ _ _ fun j0 _ => by
      split_ifs
      · exact sr2lnkrems_col_le lo nR nJ j0 Lm k.hle
      · exact Nat.zero_le _
  refine le_trans (sr2lnkreqb_sum_le _ _ _ fun κ _ => le_trans (sr2lnkreqb_sum_le _ _ _ fun j _ =>
    le_trans (sr2lnkreqb_sum_le _ _ _ fun κ' hκ' => sr2lnkreao_term_le k ko _ κ j κ' hκ'
      (hMle κ j)) (Nat.mul_le_mul_right _ k.hFX)) (Nat.mul_le_mul_right _ k.hIX))
    (Nat.mul_le_mul_right _ k.hFX)

/-- The time of the test value. -/
def sr2lnkreaaT (TI TO : ℕ) : ℕ := 120 + TI + TO

set_option maxHeartbeats 2000000 in
/-- **The test value.** -/
theorem aa {env : List ℕ} {V : Sr2lnkreceLv}
    (k : Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj P6 e E Q r pp α)
    (ko : Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB P6 e Q r nR nJ Lm) {ℓ pOut : ℕ}
    (hℓ : env.length = ℓ)
    (hW : ((X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
      X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) + pOut + pp : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkreaaE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut ℓ) env
      ((if 0 = pp then sr2lnkreaiV Y t T np K OB rad pp α pre e Q r lo xj nR nJ else 0) +
        (if pOut = pp then sr2lnkreaoV Y t T np K OB rad pp α pre e Q r lo xj nR nJ else 0))
      (sr2lnkreaaT
        (sr2lnkreaiT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
          (sr2lnkreaiTP Y FF FI Λ wm t X CH T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E)
        (sr2lnkreaoT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
          (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
          (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E)) := by
  have b1 := sr2lnkreaa_in_le k
  have b2 := sr2lnkreaa_out_le k ko
  have hWn : ∀ a : ℕ, a ≤ X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) Q Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
      X * (X * (X * (sr2lnkrewnB (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (2 ^ QM) Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) + pOut + pp →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  have gp : Sr2lnkrexG W S PB D ν (.v V.lp) env pp 15 := vat k.lp k.vp (hWn _ (by omega))
  have g0 : Sr2lnkrexG W S PB D ν (.c 0) env 0 10 := Sr2lnkrexG.c (hWn _ (by omega))
  have gO : Sr2lnkrexG W S PB D ν (.c pOut) env pOut 10 := Sr2lnkrexG.c (hWn _ (by omega))
  have gI := ain k hℓ
  have gU := aout k ko hℓ
  have e1 := eq g0 gp (fun _ => gI) (fun _ => g0)
  have e2 := eq gO gp (fun _ => gU) (fun _ => g0)
  have ha := add e1 e2 (hWn _ (by split_ifs <;> omega))
  refine ha.mono ?_
  unfold sr2lnkreaaT
  have := max_le (le_refl (sr2lnkreaiT (Y.nFam t) (sr2lnktNI Y t)
    (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaiTP Y FF FI Λ wm t X CH T)
    (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E)) (show 10 ≤ sr2lnkreaiT (Y.nFam t)
    (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaiTP Y FF FI Λ wm t X CH T)
    (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E by unfold sr2lnkreaiT; omega)
  have := max_le (le_refl (sr2lnkreaoT (Y.nFam t) (sr2lnktNI Y t)
    (sr2lnkreaiTX Y FT FF FI Λ wm t X) (sr2lnkreaoTQ Y FF Λ wm t X CF)
    (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T) (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E))
    (show 10 ≤ sr2lnkreaoT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
    (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
    (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E by unfold sr2lnkreaoT; omega)
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(d) nested kind RAM: the pair level (`ModSr2LayNestedKindRamPePr`)

Prefix `sr2lnkrepr`.

* `Sr2lnkreprK`: the **global bundle** (all facts of `Sr2lnkreaiK`/`Sr2lnkreaoK` that do not
  depend on the pair; the weight exponents of population `p` are `ee p`, at param cells
  `P + (XO + 6p) + i`; uniform word bounds at the exponent bound `E`).
* `Sr2lnkreprK.ai` / `.ao`: the pair bundles at an environment with the pair levels.
* `sr2lnkreprAE … ℓ` / `sr2lnkreprBE … ℓ` (index `i` at level `ℓ`): bind `p = i / K`,
  `α = i − p·K`, `P6 = P + (XO + 6p)`, then run `aa` at `[]` (value `C`) and at `pre` (value `A`):
  value `(sr2lnkrePair A C).1` resp. `.2`. Rules **`Sr2lnkrexG.pra`/`.prb`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

theorem sr2lnkrepr_B_mono {a1 a2 a3 a4 a5 a6 E Q C r m : ℕ} (h1 : a1 ≤ E) (h2 : a2 ≤ E)
    (h3 : a3 ≤ E) (h4 : a4 ≤ E) (h5 : a5 ≤ E) (h6 : a6 ≤ E) :
    sr2lnkrewnB a1 a2 a3 a4 a5 a6 Q C r m ≤ sr2lnkrewnB E E E E E E Q C r m := by
  have p : ∀ {a : ℕ}, a ≤ E → 2 ^ a ≤ 2 ^ E := fun h => Nat.pow_le_pow_right (by norm_num) h
  unfold sr2lnkrewnB
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (p h1) le_rfl) (p h5)) (p h6)
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (p h2) le_rfl) le_rfl) le_rfl) (p h4)) (p h6)
  · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (p h3) le_rfl) le_rfl)
      (p h4)) (p h5)

/-- The uniform weight word bound. -/
def sr2lnkreprB (E Q C r m : ℕ) : ℕ := sr2lnkrewnB E E E E E E Q C r m

/-- **The global bundle.** -/
structure Sr2lnkreprK {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (wm : ℕ)
    (W : ℤ) (S PB D : ℕ) (ν : ℕ → ℤ) (env : List ℕ) (P t : ℕ) (V : Sr2lnkreceLv)
    (G : Sr2lnkreaiL) (X CH np K OB rad FR TB : ℕ) (pre T : List ℕ)
    (POOL LO nR nJ Lm : ℕ) (lo xj : ℕ → ℕ) (XO : ℕ) (ee : ℕ → ℕ → ℕ) (E Q r : ℕ)
    (lz CF Bq QM pOut : ℕ) : Prop where
  hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g
  HF : Sr2lnkretxH Y FT FF FI Λ ks wm
  HA : Sr2lnkrefkH Γ FA Λ ks wm
  H : Sr2lnkrexrH Λ W S PB D ν env P t Γ.Kc ks
  lnT : V.lnT < env.length
  lnF : V.lnF < env.length
  lnB : V.lnB < env.length
  lpl : V.lpl < env.length
  lFR : V.lFR < env.length
  lnI : G.lnI < env.length
  lPO : G.lPO < env.length
  lLO : G.lLO < env.length
  lnR : G.lnR < env.length
  lnJ : G.lnJ < env.length
  lC : G.lC < env.length
  lr : G.lr < env.length
  vnT : env.getD V.lnT 0 = Y.nTag t
  vnF : env.getD V.lnF 0 = Y.nFam t
  vnB : env.getD V.lnB 0 = Y.nBlk t
  vpl : env.getD V.lpl 0 = pre.length
  vFR : env.getD V.lFR 0 = FR
  vnI : env.getD G.lnI 0 = sr2lnktNI Y t
  vPO : env.getD G.lPO 0 = POOL
  vLO : env.getD G.lLO 0 = LO
  vnR : env.getD G.lnR 0 = nR
  vnJ : env.getD G.lnJ 0 = nJ
  vC : env.getD G.lC 0 = Q
  vr : env.getD G.lr 0 = r
  hFX : Y.nFam t ≤ X
  hIX : sr2lnktNI Y t ≤ X
  hOB : ∀ g < sr2lnklG ent, Γ.oT g ≤ OB
  hCH : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CH
  hdig : Sr2lcDigitsAt ν FR pre
  hFB : FR + pre.length ≤ PB
  hFS : FR + pre.length ≤ S
  hv : ∀ x ∈ pre, x < rad
  hTB : ∀ y ∈ T, y ≤ TB
  hWv : ((16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X :
        ℕ) : ℤ) ≤ W
  hWd : ((Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4 : ℕ) : ℤ) ≤ W
  hWk : (((sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod : ℕ) : ℤ) ≤ W
  hWO : ((sr2lnklG ent * CH * CH + OB : ℕ) : ℤ) ≤ W
  hWB : (((TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length : ℕ) : ℤ) ≤ W
  hpool : ∀ j < nJ, ν (POOL + j) = (xj j : ℤ)
  hxX : ∀ j < nJ, xj j ≤ X
  hPB : POOL + nJ ≤ PB
  hPS : POOL + nJ ≤ S
  hlo : ∀ idx ≤ nR * nJ, ν (LO + idx) = (lo idx : ℤ)
  hle : ∀ idx, lo idx ≤ Lm
  hB : LO + nR * nJ < PB
  hS : LO + nR * nJ < S
  hWm : ((sr2lnkremsW nR nJ LO POOL Lm + Y.nTag t : ℕ) : ℤ) ≤ W
  hWt : ((16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X : ℕ) : ℤ) ≤ W
  hQ : 1 ≤ Q
  -- the weight cells
  hB6 : PB + D ≤ P + XO
  hS6 : P + XO + 6 * np ≤ S
  hc : ∀ p < np, ∀ i < 6, ν (P + (XO + 6 * p) + i) = (ee p i : ℤ)
  hE : ∀ p < np, ∀ i < 6, ee p i ≤ E
  hWw : ((2 * sr2lnkreprB E Q Q r (nJ * (nR * Lm)) + 1 + (P + XO + 6 * np) + 15 : ℕ) : ℤ) ≤ W
  hWs : ((X * X * X * (sr2lnkreprB E Q Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 : ℕ) : ℤ) ≤ W
  -- the outside part
  hlz : lz < env.length
  hvz : env.getD lz 0 = 0
  hCF : ∀ g < sr2lnklG ent, 2 ^ Γ.ch g ≤ CF
  hBq : ∀ g < sr2lnklG ent, Γ.fT g + Y.bW g + (Γ.oT g + Γ.oS g) ≤ Bq
  hWq : ((t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + Bq : ℕ) : ℤ) ≤ W
  hQM : ∀ κ' < Y.nFam t, sr2lnkreaQBF Y t κ' ≤ QM
  hWp : ((2 ^ QM + QM + 1 : ℕ) : ℤ) ≤ W
  hWOo : ((sr2lnklG ent * CH * CF + OB : ℕ) : ℤ) ≤ W
  hWwo : ((2 * sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) + 1 + (P + XO + 6 * np) + 15 : ℕ) :
    ℤ) ≤ W
  hWso : ((X * X * X * (sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2 : ℕ) : ℤ) ≤ W
  -- the pair prelude and the test value
  hWi : ((np * K + K + 1 + P + XO + 6 * np + 100 : ℕ) : ℤ) ≤ W
  hWa : ((X * (X * (X * (sr2lnkreprB E Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
      X * (X * (X * (sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) + pOut + np + 1 : ℕ) : ℤ) ≤ W

namespace Sr2lnkreprK

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t : ℕ} {V : Sr2lnkreceLv}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {XO : ℕ} {ee : ℕ → ℕ → ℕ} {E Q r : ℕ}
  {lz CF Bq QM pOut : ℕ}

theorem app (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) (xs : List ℕ) :
    Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν (env ++ xs) P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut := by
  have L : ∀ {k x : ℕ}, k < env.length → env.getD k 0 = x → (env ++ xs).getD k 0 = x :=
    fun hk h => by rw [sr2lnkrexm_getD_left _ hk, h]
  have A : ∀ {k : ℕ}, k < env.length → k < (env ++ xs).length := fun hk => by simp; omega
  exact { k with
    H := k.H.app xs
    lnT := A k.lnT, lnF := A k.lnF, lnB := A k.lnB, lpl := A k.lpl, lFR := A k.lFR,
    lnI := A k.lnI, lPO := A k.lPO, lLO := A k.lLO,
    lnR := A k.lnR, lnJ := A k.lnJ, lC := A k.lC, lr := A k.lr, hlz := A k.hlz
    vnT := L k.lnT k.vnT, vnF := L k.lnF k.vnF, vnB := L k.lnB k.vnB, vpl := L k.lpl k.vpl,
    vFR := L k.lFR k.vFR, vnI := L k.lnI k.vnI,
    vPO := L k.lPO k.vPO, vLO := L k.lLO k.vLO, vnR := L k.lnR k.vnR, vnJ := L k.lnJ k.vnJ,
    vC := L k.lC k.vC, vr := L k.lr k.vr, hvz := L k.hlz k.hvz }

theorem e_le (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR
      TB pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {p : ℕ} (hp : p < np)
    (Q' C m : ℕ) :
    sr2lnkrewnB (ee p 0) (ee p 1) (ee p 2) (ee p 3) (ee p 4) (ee p 5) Q' C r m ≤
      sr2lnkreprB E Q' C r m :=
  sr2lnkrepr_B_mono (k.hE p hp 0 (by norm_num)) (k.hE p hp 1 (by norm_num))
    (k.hE p hp 2 (by norm_num)) (k.hE p hp 3 (by norm_num)) (k.hE p hp 4 (by norm_num))
    (k.hE p hp 5 (by norm_num))

/-- **The inside pair bundle** at the pair levels (`lpl'` holds the length of `pre'`, a prefix of
at most the length of `pre`). -/
theorem ai (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {p α lp lα l6 : ℕ}
    (hp : p < np) (hα : α < K) (h1 : lp < env.length) (h2 : lα < env.length)
    (h3 : l6 < env.length) (v1 : env.getD lp 0 = p) (v2 : env.getD lα 0 = α)
    (v3 : env.getD l6 0 = P + (XO + 6 * p)) {pre' : List ℕ} {lpl' : ℕ}
    (hl : lpl' < env.length) (vl : env.getD lpl' 0 = pre'.length)
    (hdig : Sr2lcDigitsAt ν FR pre') (hpl : pre'.length ≤ pre.length)
    (hv : ∀ x ∈ pre', x < rad) :
    Sr2lnkreaiK Y FT FF FI FA Λ ks wm W S PB D ν env P t
      { V with lp := lp, lα := lα, lpl := lpl' } { G with lP6 := l6 } X CH np K OB rad FR TB
      pre' T POOL LO nR nJ Lm lo xj (P + (XO + 6 * p)) (ee p) E Q r p α := by
  have hB := k.e_le hp Q Q (nJ * (nR * Lm))
  have hd := k.hWd
  have hww := k.hWw
  have hws := k.hWs
  exact {
    hZ := k.hZ, HF := k.HF, HA := k.HA, H := k.H
    lnT := k.lnT, lnF := k.lnF, lnB := k.lnB, lpl := hl, lFR := k.lFR, lp := h1, lα := h2,
    lnI := k.lnI, lPO := k.lPO, lLO := k.lLO, lnR := k.lnR, lnJ := k.lnJ, lC := k.lC,
    lr := k.lr, lP6 := h3
    vnT := k.vnT, vnF := k.vnF, vnB := k.vnB, vpl := vl, vFR := k.vFR, vp := v1, vα := v2,
    vnI := k.vnI, vPO := k.vPO, vLO := k.vLO, vnR := k.vnR, vnJ := k.vnJ, vC := k.vC,
    vr := k.vr, vP6 := v3
    hFX := k.hFX, hIX := k.hIX, hp := hp, hα := hα, hOB := k.hOB, hCH := k.hCH
    hdig := hdig
    hFB := by have := k.hFB; omega
    hFS := by have := k.hFS; omega
    hv := hv, hTB := k.hTB, hWv := k.hWv
    hWd := le_trans (by push_cast; omega) hd
    hWk := k.hWk, hWO := k.hWO, hWB := k.hWB, hpool := k.hpool, hxX := k.hxX, hPB := k.hPB,
    hPS := k.hPS, hlo := k.hlo, hle := k.hle, hB := k.hB, hS := k.hS, hWm := k.hWm,
    hWt := k.hWt
    hB6 := by have := k.hB6; omega
    hS6 := by have := k.hS6; omega
    hc := fun i hi => k.hc p hp i hi
    hE := fun i hi => k.hE p hp i hi
    hQ := k.hQ
    hWw := le_trans (by push_cast; omega) hww
    hWs := le_trans (by
      have := Nat.mul_le_mul_left (X * X * X) (Nat.mul_le_mul_right
        ((TB + 1) ^ (sr2lnkecBlocks Γ t).length) hB)
      push_cast; exact_mod_cast (by omega)) hws }

/-- **The outside pair bundle.** -/
theorem ao (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {p : ℕ} (hp : p < np) :
    Sr2lnkreaoK Y Λ W env t lz CH CF OB Bq QM X TB (P + (XO + 6 * p)) (ee p) Q r nR nJ Lm := by
  have hB := k.e_le hp (2 ^ QM) Q (nJ * (nR * Lm))
  have hww := k.hWwo
  have hws := k.hWso
  exact {
    hlz := k.hlz, hvz := k.hvz, hCF := k.hCF, hBq := k.hBq, hWq := k.hWq, hQM := k.hQM,
    hWp := k.hWp, hWO := k.hWOo
    hWw := le_trans (by push_cast; omega) hww
    hWs := le_trans (by
      have := Nat.mul_le_mul_left (X * X * X) (Nat.mul_le_mul_right
        ((TB + 1) ^ (sr2lnkecBlocks Γ t).length) hB)
      push_cast; exact_mod_cast (by omega)) hws }

theorem wa (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {p : ℕ} (hp : p < np) :
    ((X * (X * (X * (sr2lnkrewnB (ee p 0) (ee p 1) (ee p 2) (ee p 3) (ee p 4) (ee p 5) Q Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
      X * (X * (X * (sr2lnkrewnB (ee p 0) (ee p 1) (ee p 2) (ee p 3) (ee p 4) (ee p 5) (2 ^ QM) Q r
        (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) + pOut + p : ℕ) : ℤ) ≤ W := by
  have h1 := k.e_le hp Q Q (nJ * (nR * Lm))
  have h2 := k.e_le hp (2 ^ QM) Q (nJ * (nR * Lm))
  have m1 := Nat.mul_le_mul_left X (Nat.mul_le_mul_left X (Nat.mul_le_mul_left X
    (Nat.mul_le_mul_right ((TB + 1) ^ (sr2lnkecBlocks Γ t).length) h1)))
  have m2 := Nat.mul_le_mul_left X (Nat.mul_le_mul_left X (Nat.mul_le_mul_left X
    (Nat.mul_le_mul_right ((TB + 1) ^ (sr2lnkecBlocks Γ t).length) h2)))
  refine le_trans ?_ k.hWa
  exact_mod_cast (by omega)

end Sr2lnkreprK

theorem sr2lnkrepr_get4 {E : List ℕ} {ℓ : ℕ} (hE : E.length = ℓ) (a b c d : ℕ) :
    (E ++ [a] ++ [b] ++ [c] ++ [d]).getD ℓ 0 = a ∧
    (E ++ [a] ++ [b] ++ [c] ++ [d]).getD (ℓ + 1) 0 = b ∧
    (E ++ [a] ++ [b] ++ [c] ++ [d]).getD (ℓ + 2) 0 = c ∧
    (E ++ [a] ++ [b] ++ [c] ++ [d]).getD (ℓ + 3) 0 = d ∧
    (E ++ [a] ++ [b] ++ [c] ++ [d]).length = ℓ + 4 := by
  subst hE
  simp [List.getD_eq_getElem?_getD]

/-! ## The pair expressions -/

section Exprs

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
  (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
  (lz CH CF np K OB rad : ℕ) (T : List ℕ) (pOut XO : ℕ)

/-- The pair prelude: `p = i / K`, `α = i − p K`, `P6 = P + (XO + 6p)` (index at level `ℓ`). -/
def sr2lnkreprPre (lP K XO ℓ : ℕ) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (div (v ℓ) (c K)) (lett (sub (v ℓ) (mul (v (ℓ + 1)) (c K)))
    (lett (add (v lP) (add (c XO) (mul (c 6) (v (ℓ + 1))))) body))

/-- The test value at prefix level `pl` (index at level `ℓ`, environment length `m`). -/
def sr2lnkreprAa (pl ℓ m : ℕ) : Sr2lnkrexE :=
  sr2lnkreaaE Y FT FF FI FA Λ { V with lp := ℓ + 1, lα := ℓ + 2, lpl := pl }
    { G with lP6 := ℓ + 3 } lz CH CF np K OB rad T pOut m

/-- **The pair numerator** `(sr2lnkrePair A C).1`. -/
def sr2lnkreprAE (ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkreprPre Λ.lP K XO ℓ (lett (sr2lnkreprAa Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut lz ℓ
    (ℓ + 4)) (eq (v (ℓ + 4)) (c 0) (c 0)
      (sr2lnkreprAa Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut V.lpl ℓ (ℓ + 5))))

/-- **The pair denominator** `(sr2lnkrePair A C).2`. -/
def sr2lnkreprBE (ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkreprPre Λ.lP K XO ℓ (lett (sr2lnkreprAa Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut lz ℓ
    (ℓ + 4)) (eq (v (ℓ + 4)) (c 0) (c 1) (v (ℓ + 4))))

end Exprs

/-- **The test value** of pair `(p, α)` at prefix `pre`. -/
def sr2lnkreprV {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)
    (T : List ℕ) (np K OB rad pOut : ℕ) (ee : ℕ → ℕ → ℕ) (Q r : ℕ) (lo xj : ℕ → ℕ) (nR nJ : ℕ)
    (p α : ℕ) (pre : List ℕ) : ℕ :=
  (if 0 = p then Sr2lnkrexG.sr2lnkreaiV Y t T np K OB rad p α pre (ee p) Q r lo xj nR nJ else 0) +
    (if pOut = p then Sr2lnkrexG.sr2lnkreaoV Y t T np K OB rad p α pre (ee p) Q r lo xj nR nJ
      else 0)

/-- The time of the test value. -/
def sr2lnkreprTA {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CH CF : ℕ) (T : List ℕ)
    (nR nJ QM E : ℕ) : ℕ :=
  Sr2lnkrexG.sr2lnkreaaT
    (sr2lnkreaiT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
      (sr2lnkreaiTP Y FF FI Λ wm t X CH T)
      (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) E)
    (sr2lnkreaoT (Y.nFam t) (sr2lnktNI Y t) (sr2lnkreaiTX Y FT FF FI Λ wm t X)
      (sr2lnkreaoTQ Y FF Λ wm t X CF) (sr2lnkreaoTP Y FF FI Λ wm t X CH CF T)
      (sr2lnkreaiTM (Γ := Γ) FT FA Λ wm t X nR nJ) QM E)

/-- The time of a pair expression (`n = np K`). -/
def sr2lnkreprT (TA n : ℕ) : ℕ := 2 * TA + 30 * n + 600

theorem sr2lnkrepr_pair1 (A C : ℕ) : (sr2lnkrePair A C).1 = if C = 0 then 0 else A := by
  unfold sr2lnkrePair; split_ifs <;> rfl

theorem sr2lnkrepr_pair2 (A C : ℕ) : (sr2lnkrePair A C).2 = if C = 0 then 1 else C := by
  unfold sr2lnkrePair; split_ifs <;> rfl

namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t : ℕ} {V : Sr2lnkreceLv}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {XO : ℕ} {ee : ℕ → ℕ → ℕ} {E Q r : ℕ}
  {lz CF Bq QM pOut : ℕ}

theorem sr2lnkrepr_mod {i K : ℕ} : i - i / K * K = i % K := by
  have h := Nat.div_add_mod i K
  have : i / K * K = K * (i / K) := mul_comm _ _
  omega

set_option maxHeartbeats 1000000 in
/-- **The pair prelude.** -/
theorem prl (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) (xs : List ℕ) {i : ℕ}
    (hi : i < np * K) {body : Sr2lnkrexE} {vb tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν body
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))]) vb tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkreprPre Λ.lP K XO (env.length + xs.length) body)
      (env ++ xs ++ [i]) vb (tb + 30 * i + 400) := by
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hi
    · exact h
  have hWi := k.hWi
  have hWn : ∀ a : ℕ, a ≤ np * K + K + 1 + P + XO + 6 * np + 100 → (a : ℤ) ≤ W :=
    fun a ha => le_trans (by exact_mod_cast ha) hWi
  have hpn : i / K < np := by
    rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hdK : i / K * K ≤ i := Nat.div_mul_le_self i K
  have hlP := k.H.lP
  have hvP := k.H.vP
  set ℓ := env.length + xs.length with hℓ
  have L1 : (env ++ xs ++ [i]).length = ℓ + 1 := by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega
  have gi : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ xs ++ [i]) i 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ (by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega)) (hWn _ (by
      have : i ≤ np * K := hi.le; omega))
  have gK : Sr2lnkrexG W S PB D ν (.c K) (env ++ xs ++ [i]) K 10 := c (hWn _ (by omega))
  have gd := div gi gK hK (hWn _ (by have : i ≤ np * K := hi.le; omega))
  -- `α`
  have L2 : (env ++ xs ++ [i] ++ [i / K]).length = ℓ + 2 := by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega
  have gi2 : Sr2lnkrexG W S PB D ν (.v ℓ) (env ++ xs ++ [i] ++ [i / K]) i 15 :=
    vat (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega),
      sr2lnkrexr_getD_last _ _ _ (by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega)]) (hWn _ (by
      have : i ≤ np * K := hi.le; omega))
  have gp2 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (env ++ xs ++ [i] ++ [i / K]) (i / K) 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ (by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega)) (hWn _ (by omega))
  have gK2 : Sr2lnkrexG W S PB D ν (.c K) (env ++ xs ++ [i] ++ [i / K]) K 10 :=
    c (hWn _ (by omega))
  have gm := mul gp2 gK2 (hWn _ (by have : i ≤ np * K := hi.le; omega))
  have gs := sub gi2 gm
  rw [sr2lnkrepr_mod] at gs
  -- `P6`
  have L3 : (env ++ xs ++ [i] ++ [i / K] ++ [i % K]).length = ℓ + 3 := by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega
  have gP3 : Sr2lnkrexG W S PB D ν (.v Λ.lP) (env ++ xs ++ [i] ++ [i / K] ++ [i % K]) P 15 :=
    vat (by omega) (by simp only [List.append_assoc]; rw [sr2lnkrexm_getD_left _ hlP, hvP])
      (hWn _ (by omega))
  have gp3 : Sr2lnkrexG W S PB D ν (.v (ℓ + 1)) (env ++ xs ++ [i] ++ [i / K] ++ [i % K])
      (i / K) 15 :=
    vat (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega),
      sr2lnkrexr_getD_last _ _ _ (by simp only [hℓ, List.length_append, List.length_singleton, List.length_cons, List.length_nil] <;> omega)]) (hWn _ (by omega))
  have g6 : Sr2lnkrexG W S PB D ν (.c 6) (env ++ xs ++ [i] ++ [i / K] ++ [i % K]) 6 10 :=
    c (hWn _ (by omega))
  have gX : Sr2lnkrexG W S PB D ν (.c XO) (env ++ xs ++ [i] ++ [i / K] ++ [i % K]) XO 10 :=
    c (hWn _ (by omega))
  have g6p := mul g6 gp3 (hWn _ (by omega))
  have gX6 := add gX g6p (hWn _ (by omega))
  have gA := add gP3 gX6 (hWn _ (by omega))
  have := sr2lnkrexr_divs i K
  exact (lett gd (lett gs (lett gA hb))).mono (by omega)

theorem sr2lnkrepr_k4 (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad
      FR TB pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) (xs : List ℕ) (a b c d : ℕ) :
    Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν (env ++ xs ++ [a] ++ [b] ++ [c] ++ [d]) P t V G X
      CH np K OB rad FR TB pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut := by
  have e : env ++ xs ++ [a] ++ [b] ++ [c] ++ [d] = env ++ (xs ++ [a] ++ [b] ++ [c] ++ [d]) := by
    simp only [List.append_assoc]
  rw [e]; exact k.app _

theorem sr2lnkrepr_TA_ge (wm t X CH CF : ℕ) (T : List ℕ) (nR nJ QM E : ℕ) :
    10 ≤ sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E := by
  unfold sr2lnkreprTA sr2lnkreaaT; omega

set_option maxHeartbeats 2000000 in
/-- **The pair numerator.** -/
theorem pra (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) (xs : List ℕ) {i : ℕ}
    (hi : i < np * K) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkreprAE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut XO (env.length + xs.length))
      (env ++ xs ++ [i])
      (sr2lnkrePair (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
        (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])).1
      (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K)) := by
  rw [sr2lnkrepr_pair1]
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hi
    · exact h
  have hp : i / K < np := by rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hα : i % K < K := Nat.mod_lt _ hK
  have hTA := sr2lnkrepr_TA_ge (Y := Y) (FT := FT) (FF := FF) (FI := FI) (FA := FA) (Λ := Λ)
    wm t X CH CF T nR nJ QM E
  have k4 := sr2lnkrepr_k4 k xs i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  obtain ⟨-, g1, g2, g3, gl⟩ := sr2lnkrepr_get4 (E := env ++ xs)
    (ℓ := env.length + xs.length) (by simp) i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  have kC := k4.ai hp hα (by omega) (by omega) (by omega) g1 g2 g3 (pre' := []) k4.hlz k4.hvz
    (fun s hs => absurd hs (Nat.not_lt_zero _)) (Nat.zero_le _)
    (fun x hx => absurd hx (List.not_mem_nil))
  have gC := aa kC (k4.ao hp) gl (k4.wa hp)
  set Cv := sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [] with hCv
  have k5 := k4.app [Cv]
  have gl5 : (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]).length =
      env.length + xs.length + 5 := by simp only [List.length_append] at gl ⊢; simp
  have kA := k5.ai hp hα (lp := env.length + xs.length + 1) (lα := env.length + xs.length + 2)
    (l6 := env.length + xs.length + 3) (by omega) (by omega) (by omega)
    (by rw [sr2lnkrexm_getD_left _ (by omega), g1]) (by rw [sr2lnkrexm_getD_left _ (by omega), g2])
    (by rw [sr2lnkrexm_getD_left _ (by omega), g3]) k5.lpl k5.vpl k5.hdig le_rfl k5.hv
  have gA := aa kA (k5.ao hp) gl5 (k5.wa hp)
  have gv : Sr2lnkrexG W S PB D ν (.v (env.length + xs.length + 4))
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]) Cv 15 :=
    vat (by omega) (sr2lnkrexr_getD_last _ _ _ gl.symm) gC.le
  have g0 : Sr2lnkrexG W S PB D ν (.c 0)
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]) 0 10 :=
    c (by simpa using gC.W0)
  refine (prl k xs hi (lett gC (eq gv g0 (fun _ => g0) (fun _ => gA)))).mono ?_
  unfold sr2lnkreprT sr2lnkreprTA at *
  have := max_le (show 10 ≤ _ from hTA) (le_refl _)
  have : i ≤ np * K := hi.le
  omega

set_option maxHeartbeats 2000000 in
/-- **The pair denominator.** -/
theorem prb (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) (xs : List ℕ) {i : ℕ}
    (hi : i < np * K) :
    Sr2lnkrexG W S PB D ν
      (sr2lnkreprBE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut XO (env.length + xs.length))
      (env ++ xs ++ [i])
      (sr2lnkrePair (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
        (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])).2
      (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K)) := by
  rw [sr2lnkrepr_pair2]
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hi
    · exact h
  have hp : i / K < np := by rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hα : i % K < K := Nat.mod_lt _ hK
  have hTA := sr2lnkrepr_TA_ge (Y := Y) (FT := FT) (FF := FF) (FI := FI) (FA := FA) (Λ := Λ)
    wm t X CH CF T nR nJ QM E
  have k4 := sr2lnkrepr_k4 k xs i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  obtain ⟨-, g1, g2, g3, gl⟩ := sr2lnkrepr_get4 (E := env ++ xs)
    (ℓ := env.length + xs.length) (by simp) i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  have kC := k4.ai hp hα (by omega) (by omega) (by omega) g1 g2 g3 (pre' := []) k4.hlz k4.hvz
    (fun s hs => absurd hs (Nat.not_lt_zero _)) (Nat.zero_le _)
    (fun x hx => absurd hx (List.not_mem_nil))
  have gC := aa kC (k4.ao hp) gl (k4.wa hp)
  set Cv := sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [] with hCv
  have gv : Sr2lnkrexG W S PB D ν (.v (env.length + xs.length + 4))
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]) Cv 15 :=
    vat (by simp only [List.length_append] at gl ⊢; simp)
      (sr2lnkrexr_getD_last _ _ _ gl.symm) gC.le
  have g0 : Sr2lnkrexG W S PB D ν (.c 0)
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]) 0 10 :=
    c (by simpa using gC.W0)
  have g1' : Sr2lnkrexG W S PB D ν (.c 1)
      (env ++ xs ++ [i] ++ [i / K] ++ [i % K] ++ [P + (XO + 6 * (i / K))] ++ [Cv]) 1 10 :=
    c (by have := k.hWi; push_cast at this; omega)
  refine (prl k xs hi (lett gC (eq gv g0 (fun _ => g1') (fun _ => gv)))).mono ?_
  unfold sr2lnkreprT sr2lnkreprTA at *
  have : max 10 15 ≤ 15 := max_le (by norm_num) le_rfl
  have : i ≤ np * K := hi.le
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W16(d) nested kind RAM: the capped fraction as an expression (`ModSr2LayNestedKindRamPeFr`)

Prefix `sr2lnkrefr`.

* **`sr2lnkrefr_F`** (math): the folded fraction `sr2lnkreF f n` of Ef is
  `(Σ_i a_i Π_{j≠i} b_j, Π_j b_j)` (written with `if j = i then 1 else b_j`).
* `sr2lnkrefrE ℓ n D cap aE bE` computes `sr2lnkreVal D cap f n` with `f i = (a i, b i)`;
  `aE ℓ'` / `bE ℓ'` are the pair expressions at environment length `ℓ' + 1` with the index at
  level `ℓ'`. **`Sr2lnkrexG.fr`**: value, safety and time `sr2lnkrefrT`, word `sr2lnkreW`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. Math -/

/-- The numerator `Σ_i a_i Π_{j≠i} b_j`. -/
def sr2lnkrefrP (f : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (f i).1 * ∏ j ∈ range n, (if j = i then 1 else (f j).2)

theorem sr2lnkrefr_F (f : ℕ → ℕ × ℕ) :
    ∀ n, sr2lnkreF f n = (sr2lnkrefrP f n, ∏ j ∈ range n, (f j).2)
  | 0 => by simp [sr2lnkreF, sr2lnkrefrP]
  | n + 1 => by
    rw [sr2lnkreF, sr2lnkrefr_F f n]
    simp only [sr2lnkreStep, Prod.mk.injEq]
    refine ⟨?_, (prod_range_succ _ _).symm⟩
    unfold sr2lnkrefrP
    rw [sum_range_succ, sum_mul]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      rw [prod_range_succ, if_neg (by omega), mul_assoc]
    · rw [prod_range_succ, if_pos rfl, mul_one]
      congr 1
      exact prod_congr rfl fun j hj => by rw [if_neg (by have := mem_range.1 hj; omega)]

theorem sr2lnkrefr_inner_le (f : ℕ → ℕ × ℕ) {V M : ℕ} (hV : 1 ≤ V)
    (hb : ∀ j < M, (f j).2 ≤ V) (i : ℕ) :
    ∀ m ≤ M, ∏ j ∈ range m, (if j = i then 1 else (f j).2) ≤ V ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    rw [prod_range_succ, pow_succ]
    refine Nat.mul_le_mul (sr2lnkrefr_inner_le f hV hb i m (by omega)) ?_
    split_ifs
    · exact hV
    · exact hb m (by omega)

theorem sr2lnkrefr_Q_le (f : ℕ → ℕ × ℕ) {V M : ℕ} (hb : ∀ j < M, (f j).2 ≤ V) :
    ∀ m ≤ M, ∏ j ∈ range m, (f j).2 ≤ V ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    rw [prod_range_succ, pow_succ]
    exact Nat.mul_le_mul (sr2lnkrefr_Q_le f hb m (by omega)) (hb m (by omega))

theorem sr2lnkrefr_Q_pos (f : ℕ → ℕ × ℕ) {M : ℕ} (hb : ∀ j < M, 1 ≤ (f j).2) :
    ∀ m ≤ M, 1 ≤ ∏ j ∈ range m, (f j).2
  | 0, _ => by simp
  | m + 1, hm => by
    rw [prod_range_succ]
    have h1 := sr2lnkrefr_Q_pos f hb m (by omega)
    have h2 := hb m (by omega)
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

theorem sr2lnkrefr_P_le (f : ℕ → ℕ × ℕ) {V n : ℕ} (hV : 1 ≤ V) (ha : ∀ j < n, (f j).1 ≤ V)
    (hb : ∀ j < n, (f j).2 ≤ V) : ∀ m ≤ n,
    ∑ i ∈ range m, (f i).1 * ∏ j ∈ range n, (if j = i then 1 else (f j).2) ≤ m * V ^ (n + 1)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [sum_range_succ, Nat.add_mul, one_mul]
    refine Nat.add_le_add (sr2lnkrefr_P_le f hV ha hb m (by omega)) ?_
    rw [pow_succ, Nat.mul_comm (V ^ n)]
    exact Nat.mul_le_mul (ha m (by omega)) (sr2lnkrefr_inner_le f hV hb m n le_rfl)

/-! ## 2. The expression -/

/-- `Π_{j < n} b_j` (environment length `ℓ`). -/
def sr2lnkrefrQE (ℓ n : ℕ) (bE : ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  red .prod (c n) (c 1) (bE ℓ)

/-- `Σ_{i < n} a_i Π_{j ≠ i} b_j` (environment length `ℓ`). -/
def sr2lnkrefrPE (ℓ n : ℕ) (aE bE : ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  red .sum (c n) (c 0)
    (mul (aE ℓ) (red .prod (c n) (c 1) (Sr2lnkrexE.eq (v (ℓ + 1)) (v ℓ) (c 1) (bE (ℓ + 1)))))

/-- **The capped fraction** `sr2lnkreVal D cap f n` (environment length `ℓ`). -/
def sr2lnkrefrE (ℓ n D cap : ℕ) (aE bE : ℕ → Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lnkrefrPE ℓ n aE bE) (lett (sr2lnkrefrQE (ℓ + 1) n bE)
    (Sr2lnkrexE.lt (mul (c D) (v ℓ)) (mul (c cap) (v (ℓ + 1)))
      (Sr2lnkrexE.div (mul (c D) (v ℓ)) (v (ℓ + 1))) (c cap)))

/-- The time of the capped fraction. -/
def sr2lnkrefrT (n cap ta tb : ℕ) : ℕ :=
  400 + 30 * cap + n * (tb + 50) + n * (ta + n * (tb + 102) + 120)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The capped fraction.** -/
theorem fr {ℓ n Dn cap : ℕ} (hℓ : env.length = ℓ) {aE bE : ℕ → Sr2lnkrexE} {a b : ℕ → ℕ}
    {ta tb V : ℕ}
    (ha : ∀ xs : List ℕ, ∀ i < n,
      Sr2lnkrexG W S PB D ν (aE (ℓ + xs.length)) (env ++ xs ++ [i]) (a i) ta)
    (hb : ∀ xs : List ℕ, ∀ i < n,
      Sr2lnkrexG W S PB D ν (bE (ℓ + xs.length)) (env ++ xs ++ [i]) (b i) tb)
    (hV1 : 1 ≤ V) (haV : ∀ i < n, a i ≤ V) (hbV : ∀ i < n, b i ≤ V)
    (hb1 : ∀ i < n, 1 ≤ b i) (hW : ((sr2lnkreW n Dn cap V : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrefrE ℓ n Dn cap aE bE) env
      (sr2lnkreVal Dn cap (fun i => (a i, b i)) n) (sr2lnkrefrT n cap ta tb) := by
  subst hℓ
  set f : ℕ → ℕ × ℕ := fun i => (a i, b i) with hf
  set X := (n + 1) * (V + 1) ^ (n + 1) with hX
  have hX1 : 1 ≤ (V + 1) ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  have hVn : ∀ m ≤ n + 1, V ^ m ≤ (V + 1) ^ (n + 1) := fun m hm =>
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) hm)
  have hnX : n + 1 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hVX : (V + 1) ^ (n + 1) ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hWX : (Dn + cap + 1) * X ≤ sr2lnkreW n Dn cap V := by
    unfold sr2lnkreW; rw [hX, Nat.mul_assoc]
  have hWn : ∀ y : ℕ, y ≤ (Dn + cap + 1) * X → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy.trans hWX) hW
  have hXle : X ≤ (Dn + cap + 1) * X := Nat.le_mul_of_pos_left _ (by omega)
  have hDX : Dn * X ≤ (Dn + cap + 1) * X := Nat.mul_le_mul_right _ (by omega)
  have hcX : cap * X ≤ (Dn + cap + 1) * X := Nat.mul_le_mul_right _ (by omega)
  have hW0 : ∀ y : ℕ, y ≤ X → (y : ℤ) ≤ W := fun y hy => hWn y (hy.trans hXle)
  have fa : ∀ i < n, (f i).1 ≤ V := fun i hi => haV i hi
  have fb : ∀ i < n, (f i).2 ≤ V := fun i hi => hbV i hi
  have fb1 : ∀ i < n, 1 ≤ (f i).2 := fun i hi => hb1 i hi
  -- the values
  set Pv := sr2lnkrefrP f n with hPv
  set Qv := ∏ j ∈ range n, (f j).2 with hQv
  have hPle : Pv ≤ X := by
    have := sr2lnkrefr_P_le f hV1 fa fb n le_rfl
    refine this.trans (Nat.mul_le_mul (by omega) (hVn _ le_rfl))
  have hQle : Qv ≤ (V + 1) ^ (n + 1) := (sr2lnkrefr_Q_le f fb n le_rfl).trans (hVn _ (by omega))
  have hQ1 : 1 ≤ Qv := sr2lnkrefr_Q_pos f fb1 n le_rfl
  -- `Q`
  have gQ : ∀ xs : List ℕ, Sr2lnkrexG W S PB D ν (sr2lnkrefrQE (env.length + xs.length) n bE)
      (env ++ xs) Qv (50 + n * (tb + 50)) := by
    intro xs
    have gn : Sr2lnkrexG W S PB D ν (.c n) (env ++ xs) n 10 := c (hW0 _ (by omega))
    have := prod (tb := tb) (fun j => (f j).2) gn (by
        have := hW0 (n + 1) hnX; push_cast at this ⊢; omega)
      (fun j hj => hb xs j hj)
      (fun j hj => hW0 _ ((sr2lnkrefr_Q_le f fb j hj).trans ((hVn j (by omega)).trans hVX)))
    exact this.mono (by omega)
  -- `P`
  have gP : Sr2lnkrexG W S PB D ν (sr2lnkrefrPE env.length n aE bE) env Pv
      (50 + n * (ta + n * (tb + 102) + 120)) := by
    have gn : Sr2lnkrexG W S PB D ν (.c n) env n 10 := c (hW0 _ (by omega))
    refine (sum (tb := ta + n * (tb + 102) + 70) _ gn
      (by have := hW0 (n + 1) hnX; push_cast at this ⊢; omega) (fun i hi => ?_)
      (hW0 _ hPle)).mono ?_
    · have gA := ha [] i hi
      simp only [List.length_nil, Nat.add_zero, List.append_nil] at gA
      have gn' : Sr2lnkrexG W S PB D ν (.c n) (env ++ [i]) n 10 := c (hW0 _ (by omega))
      have gI := prod (tb := tb + 52) (fun j => if j = i then 1 else (f j).2) gn'
        (by have := hW0 (n + 1) hnX; push_cast at this ⊢; omega) (fun j hj => by
          have g1 : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (env ++ [i] ++ [j]) j 15 :=
            vat (by simp) (sr2lnkrexr_getD_last _ _ _ (by simp)) (hW0 _ (by omega))
          have g2 : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [i] ++ [j]) i 15 :=
            vat (by simp) (by rw [sr2lnkrexm_getD_left _ (by simp), sr2lnkrexr_getD_last _ _ _ rfl])
              (hW0 _ (by omega))
          have gB := hb [i] j hj
          simp only [List.length_singleton] at gB
          have h1 : Sr2lnkrexG W S PB D ν (.c 1) (env ++ [i] ++ [j]) 1 10 := c (hW0 _ (by omega))
          refine (eq g1 g2 (fun _ => h1) (fun _ => gB)).mono ?_
          have := max_le (show 10 ≤ tb + 10 by omega) (le_refl (tb + 10))
          have := le_max_left 10 tb; have := le_max_right 10 tb
          omega)
        (fun m hm => hW0 _ ((sr2lnkrefr_inner_le f hV1 fb i m hm).trans
          ((hVn m (by omega)).trans hVX)))
      have hai : (f i).1 * ∏ j ∈ range n, (if j = i then 1 else (f j).2) ≤ X := by
        refine le_trans (Nat.mul_le_mul (fa i hi) (sr2lnkrefr_inner_le f hV1 fb i n le_rfl)) ?_
        rw [← pow_succ']
        exact (hVn _ le_rfl).trans hVX
      have gm := mul gA gI (hW0 _ hai)
      refine gm.mono ?_
      have : n * (tb + 52 + 50) = n * (tb + 102) := by ring_nf
      omega
    · have : n * (ta + n * (tb + 102) + 70 + 50) = n * (ta + n * (tb + 102) + 120) := by ring_nf
      omega
  -- the final test
  have hfin : Sr2lnkrexG W S PB D ν
      (Sr2lnkrexE.lt (.mul (.c Dn) (.v env.length)) (.mul (.c cap) (.v (env.length + 1)))
        (.div (.mul (.c Dn) (.v env.length)) (.v (env.length + 1))) (.c cap))
      (env ++ [Pv] ++ [Qv]) (if Dn * Pv < cap * Qv then Dn * Pv / Qv else cap)
      (102 + max (150 + 30 * cap) 10) := by
    have gp : Sr2lnkrexG W S PB D ν (.v env.length) (env ++ [Pv] ++ [Qv]) Pv 15 :=
      vat (by simp) (by rw [sr2lnkrexm_getD_left _ (by simp), sr2lnkrexr_getD_last _ _ _ rfl])
        (hW0 _ hPle)
    have gq : Sr2lnkrexG W S PB D ν (.v (env.length + 1)) (env ++ [Pv] ++ [Qv]) Qv 15 :=
      vat (by simp) (sr2lnkrexr_getD_last _ _ _ (by simp)) (hW0 _ (hQle.trans hVX))
    have gD : Sr2lnkrexG W S PB D ν (.c Dn) (env ++ [Pv] ++ [Qv]) Dn 10 :=
      c (hWn _ (by have := Nat.mul_le_mul_left Dn (show 1 ≤ X by omega); nlinarith))
    have gc : Sr2lnkrexG W S PB D ν (.c cap) (env ++ [Pv] ++ [Qv]) cap 10 :=
      c (hWn _ (by have := Nat.mul_le_mul_left cap (show 1 ≤ X by omega); nlinarith))
    have hDP : Dn * Pv ≤ Dn * X := Nat.mul_le_mul_left _ hPle
    have hcQ : cap * Qv ≤ cap * X := Nat.mul_le_mul_left _ (hQle.trans hVX)
    have m1 := mul gD gp (hWn _ (hDP.trans hDX))
    have m2 := mul gc gq (hWn _ (hcQ.trans hcX))
    refine (lt (tp := 150 + 30 * cap) m1 m2 (fun hlt => ?_) (fun _ => gc)).mono (by omega)
    have hQX : Qv + 1 ≤ X := by
      have h1 : Qv ≤ V ^ n := sr2lnkrefr_Q_le f fb n le_rfl
      have h2 : V ^ n ≤ (V + 1) ^ n := Nat.pow_le_pow_left (by omega) n
      have h3 : (V + 1) ^ n < (V + 1) ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hD1 : (Dn + 1) * X ≤ (Dn + cap + 1) * X := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hD1
    have hd := div m1 gq hQ1 (hWn _ (by omega))
    refine hd.mono ?_
    have hq : Dn * Pv / Qv < cap := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
      rw [Nat.mul_comm] at hlt; linarith [hlt])
    unfold srDivNatSteps
    omega
  have hQ' := gQ [Pv]
  simp only [List.length_singleton] at hQ'
  have hall := lett gP (lett hQ' hfin)
  have hval : sr2lnkreVal Dn cap f n = (if Dn * Pv < cap * Qv then Dn * Pv / Qv else cap) := by
    unfold sr2lnkreVal; rw [sr2lnkrefr_F f n]
  rw [hval]
  refine hall.mono ?_
  unfold sr2lnkrefrT
  have := max_le (show 150 + 30 * cap ≤ 150 + 30 * cap by omega) (show 10 ≤ 150 + 30 * cap by omega)
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Nested kind RAM pe: the top expression (`ModSr2LayNestedKindRamPeTp`)

Prefix `sr2lnkrtp`. Part Tp of the design note in ModSr2LayNestedKindRamPeDone.
* `sr2lnkrtp_V_le`: the pair test value is at most `sr2lnkrtpV` (both halves), for any prefix.
* **`Sr2lnkrexG.top`**: `sr2lnkrtpE` (the capped fraction of the pair expressions) has value
  `sr2lnkreVal 1 (np K + 1) f (np K)`, `f i = sr2lnkrePair (A i pre) (A i [])`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- The uniform bound of a pair test value. -/
def sr2lnkrtpV {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (t X TB E Q r nR nJ Lm QM : ℕ) :
    ℕ :=
  X * (X * (X * (sr2lnkreprB E Q Q r (nJ * (nR * Lm)) * (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
    X * (X * (X * (sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length)))

/-- **The top expression**: the capped fraction of the pair expressions. -/
def sr2lnkrtpE {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
    (lz CH CF np K OB rad : ℕ) (T : List ℕ) (pOut XO ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkrefrE ℓ (np * K) 1 (np * K + 1)
    (sr2lnkreprAE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut XO)
    (sr2lnkreprBE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut XO)

namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t : ℕ} {V : Sr2lnkreceLv}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {XO : ℕ} {ee : ℕ → ℕ → ℕ} {E Q r : ℕ}
  {lz CF Bq QM pOut : ℕ}

/-- **The pair test value is bounded.** -/
theorem sr2lnkrtp_V_le
    (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {i : ℕ} (hi : i < np * K)
    {pre' : List ℕ} {lpl' : ℕ} (hl : lpl' < env.length) (vl : env.getD lpl' 0 = pre'.length)
    (hdig : Sr2lcDigitsAt ν FR pre') (hpl : pre'.length ≤ pre.length)
    (hv : ∀ x ∈ pre', x < rad) :
    sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre' ≤
      sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hi
    · exact h
  have hp : i / K < np := by rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hα : i % K < K := Nat.mod_lt _ hK
  have k4 := sr2lnkrepr_k4 k ([] : List ℕ) i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  obtain ⟨-, g1, g2, g3, gl⟩ := sr2lnkrepr_get4 (E := env ++ ([] : List ℕ)) (ℓ := env.length)
    (by simp) i (i / K) (i % K) (P + (XO + 6 * (i / K)))
  have kC := k4.ai hp hα (lp := env.length + 1) (lα := env.length + 2)
    (l6 := env.length + 3) (by simp at gl ⊢) (by simp at gl ⊢)
    (by simp at gl ⊢) g1 g2 g3 (pre' := pre') (lpl' := lpl')
    (by simp at gl ⊢; omega)
    (by simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hl] using vl) hdig hpl hv
  have ko := k4.ao (pOut := pOut) hp
  unfold sr2lnkreprV sr2lnkrtpV
  have h1 := sr2lnkreaa_in_le kC
  have h2 := sr2lnkreaa_out_le (V := { V with lp := env.length + 1, lα := env.length + 2, lpl := lpl' })
    (G := { G with lP6 := env.length + 3 }) kC ko
  have b1 := Nat.mul_le_mul_left X (Nat.mul_le_mul_left X (Nat.mul_le_mul_left X
    (Nat.mul_le_mul_right ((TB + 1) ^ (sr2lnkecBlocks Γ t).length) (k.e_le hp Q Q (nJ * (nR * Lm))))))
  have b2 := Nat.mul_le_mul_left X (Nat.mul_le_mul_left X (Nat.mul_le_mul_left X
    (Nat.mul_le_mul_right ((TB + 1) ^ (sr2lnkecBlocks Γ t).length)
      (k.e_le hp (2 ^ QM) Q (nJ * (nR * Lm))))))
  split <;> split <;> omega

set_option maxHeartbeats 4000000 in
/-- **The pe value.** -/
theorem top
    (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν env P t V G X CH np K OB rad FR TB
      pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut) {ℓ : ℕ} (hℓ : env.length = ℓ)
    (hW : ((sr2lnkreW (np * K) 1 (np * K + 1) (sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM + 1) :
      ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtpE Y FT FF FI FA Λ V G lz CH CF np K OB rad T pOut XO ℓ) env
      (sr2lnkreVal 1 (np * K + 1)
        (fun i => (sr2lnkrePair
            (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
            (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])))
        (np * K))
      (sr2lnkrefrT (np * K) (np * K + 1)
        (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K))
        (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K))) := by
  subst hℓ
  have hVp : ∀ i < np * K, sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K)
      pre ≤ sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM := fun i hi =>
    sr2lnkrtp_V_le k hi k.lpl k.vpl k.hdig le_rfl k.hv
  have hVn : ∀ i < np * K, sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K)
      [] ≤ sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM := fun i hi =>
    sr2lnkrtp_V_le k hi k.hlz k.hvz (fun s hs => absurd hs (Nat.not_lt_zero _)) (Nat.zero_le _)
      (fun x hx => absurd hx List.not_mem_nil)
  unfold sr2lnkrtpE
  exact fr (a := fun i => (sr2lnkrePair
      (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
      (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])).1)
    (b := fun i => (sr2lnkrePair
      (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
      (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])).2)
    (V := sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM + 1) rfl
    (fun xs i hi => pra k xs hi) (fun xs i hi => prb k xs hi) (by omega)
    (fun i hi => by
      rw [sr2lnkrepr_pair1]; split_ifs
      · exact Nat.zero_le _
      · have := hVp i hi; omega)
    (fun i hi => by
      rw [sr2lnkrepr_pair2]; split_ifs
      · omega
      · have := hVn i hi; omega)
    (fun i hi => by rw [sr2lnkrepr_pair2]; split_ifs <;> omega) hW

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Nested kind RAM pe: reading the globals (`ModSr2LayNestedKindRamPeTr`)

Prefix `sr2lnkrtr`. Part Tp (globals) of the design note in ModSr2LayNestedKindRamPeDone.
* `sr2lnkrtrRd lP off`: the expression `ld (v lP + off)` (a parameter-block cell).
* **`Sr2lnkrexG.prd`**: its value is `y` when `ν (P + off) = y`, with `P` at level `lP`.
* `sr2lnkrtrPre ℓ lP body`: five `lett`s binding `t, Kc, nTag, nFam, nBlk` at levels
  `ℓ … ℓ + 4` (cells `M + 2, 3, 9, 11, 14`), then `body`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- Read the parameter cell `P + off` (`P` at level `lP`). -/
def sr2lnkrtrRd (lP off : ℕ) : Sr2lnkrexE := .ld (.add (.v lP) (.c off))

/-- Bind five parameter cells at levels `ℓ … ℓ + 4`, then `body`. -/
def sr2lnkrtrPre (lP o1 o2 o3 o4 o5 : ℕ) (body : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (sr2lnkrtrRd lP o1) (.lett (sr2lnkrtrRd lP o2) (.lett (sr2lnkrtrRd lP o3)
    (.lett (sr2lnkrtrRd lP o4) (.lett (sr2lnkrtrRd lP o5) body))))

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- **A parameter cell.** -/
theorem prd {lP off P y : ℕ} (hlP : lP < env.length) (hP : env.getD lP 0 = P)
    (hS : P + off < S) (hout : P + off < PB ∨ PB + D ≤ P + off) (hy : ν (P + off) = y)
    (hW : ((P + off : ℕ) : ℤ) ≤ W) (hy' : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtrRd lP off) env y (15 + (15 + 10 + 20)) := by
  have hP' : (P : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have gv : Sr2lnkrexG W S PB D ν (.v lP) env P 15 := by
    have := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlP (by rw [hP]; exact hP')
    rwa [hP] at this
  have gc : Sr2lnkrexG W S PB D ν (.c off) env off 10 := Sr2lnkrexG.c (le_trans (by
    exact_mod_cast Nat.le_add_left _ _) hW)
  have ga := Sr2lnkrexG.add gv gc hW
  have := ldv ga hS hout hy hy'
  exact this.mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **Five parameter cells.** -/
theorem pre5 {lP o1 o2 o3 o4 o5 B P y1 y2 y3 y4 y5 : ℕ} (hlP : lP < env.length)
    (hP : env.getD lP 0 = P) (hPB : PB + D ≤ P) (hS : P + B < S) (hW : ((P + B : ℕ) : ℤ) ≤ W)
    (h1 : o1 ≤ B) (h2 : o2 ≤ B) (h3 : o3 ≤ B) (h4 : o4 ≤ B) (h5 : o5 ≤ B)
    (c1 : ν (P + o1) = y1) (c2 : ν (P + o2) = y2) (c3 : ν (P + o3) = y3)
    (c4 : ν (P + o4) = y4) (c5 : ν (P + o5) = y5)
    (w1 : (y1 : ℤ) ≤ W) (w2 : (y2 : ℤ) ≤ W) (w3 : (y3 : ℤ) ≤ W) (w4 : (y4 : ℤ) ≤ W)
    (w5 : (y5 : ℤ) ≤ W) {body : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν body (env ++ [y1] ++ [y2] ++ [y3] ++ [y4] ++ [y5]) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtrPre lP o1 o2 o3 o4 o5 body) env y (tb + 5 * (15 + 60 + 15)) := by
  have wo : ∀ o, o ≤ B → ((P + o : ℕ) : ℤ) ≤ W := fun o ho =>
    le_trans (by exact_mod_cast Nat.add_le_add_left ho P) hW
  have rd : ∀ {o y : ℕ} {env' : List ℕ}, o ≤ B → lP < env'.length → env'.getD lP 0 = P →
      ν (P + o) = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W S PB D ν (sr2lnkrtrRd lP o) env' y (15 + (15 + 10 + 20)) :=
    fun ho hl hg hy hw => prd hl hg (by omega) (Or.inr (by omega)) hy (wo _ ho) hw
  have ex : ∀ (xs : List ℕ), env.getD lP 0 = P → (env ++ xs).getD lP 0 = P := fun xs h => by
    rw [sr2lnkrexm_getD_left _ hlP, h]
  have g1 := rd (env' := env) h1 hlP hP c1 w1
  have g2 := rd (env' := env ++ [y1]) h2 (by simp; omega) (ex _ hP) c2 w2
  have g3 := rd (env' := env ++ [y1] ++ [y2]) h3 (by simp; omega) (by
    rw [sr2lnkrexm_getD_left _ (by simp; omega), ex _ hP]) c3 w3
  have g4 := rd (env' := env ++ [y1] ++ [y2] ++ [y3]) h4 (by simp; omega) (by
    rw [sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ (by simp; omega),
      ex _ hP]) c4 w4
  have g5 := rd (env' := env ++ [y1] ++ [y2] ++ [y3] ++ [y4]) h5 (by simp; omega) (by
    rw [sr2lnkrexm_getD_left _ (by simp; omega), sr2lnkrexm_getD_left _ (by simp; omega),
      sr2lnkrexm_getD_left _ (by simp; omega), ex _ hP]) c5 w5
  exact (lett g1 (lett g2 (lett g3 (lett g4 (lett g5 hb))))).mono (by omega)

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Nested kind RAM pe: the globals chain (`ModSr2LayNestedKindRamPeGl`)

Prefix `sr2lnkrpd`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

section NI

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)

theorem sr2lnkrpd_R_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (g c q : ℕ) :
    Y.rT g c q = Y.rF g c q * sr2lnktRI Y g c q := by
  unfold Sr2lnkdSplit.rT Sr2lnkdSplit.rF sr2lnktRI sr2lnklR sr2lnktWI
  have := hZ g
  by_cases h1 : c < Γ.ks g
  · by_cases h2 : q = 0
    · simp only [h1, h2, ite_true]; rw [← pow_add]; congr 1; omega
    · simp only [h1, h2, ite_true, ite_false]; rw [← pow_add]; congr 1; omega
  · simp [h1]

theorem sr2lnkrpd_nTag_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (t : ℕ) :
    Y.nTag t = Y.nFam t * sr2lnktNI Y t := by
  unfold Sr2lnkdSplit.nTag Sr2lnkdSplit.nFam sr2lnktNI sr2lnklBs
  rw [List.prod_ofFn, List.prod_ofFn, List.prod_ofFn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => sr2lnkrpd_R_eq Y hZ _ _ _

theorem sr2lnkrpd_nFam_pos (t : ℕ) : 0 < Y.nFam t := by
  unfold Sr2lnkdSplit.nFam
  exact sr2lnkl_bs_prod_pos (sr2lnklR_pos _ _)

theorem sr2lnkrpd_nI (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g) (t : ℕ) :
    Y.nTag t / Y.nFam t = sr2lnktNI Y t := by
  rw [sr2lnkrpd_nTag_eq Y hZ t]
  exact Nat.mul_div_cancel_left _ (sr2lnkrpd_nFam_pos Y t)

end NI



/-! ## The globals expression -/

/-- **The globals chain and the top expression.** `ℓ` is the length of the argument list, `M` the
offset of the generic param cells (`sr2lnkrmM`). Levels: `t, Kc, nTag, nFam, nBlk` at `ℓ … ℓ+4`,
`nI` at `ℓ+5`, `r` at `ℓ+6`, `Pc` at `ℓ+7`, `Q = 2^Pc` at `ℓ+8`, the zero at `ℓ+9`; the pair index
at `ℓ+10`. -/
def sr2lnkrpdE {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
    (CH CF np K OB rad : ℕ) (T : List ℕ) (pOut XO M ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkrtrPre Λ.lP (M + 2) (M + 3) (M + 9) (M + 11) (M + 14)
    (lett (sr2lnkrexmLdiv (ℓ + 5) (v (ℓ + 2)) (v (ℓ + 3)))
      (lett (c 1) (lett (sr2lnkreqbPcE Γ (ℓ + 7) Λ) (lett (pow2 (v (ℓ + 7)))
        (lett (c 0) (sr2lnkrtpE Y FT FF FI FA Λ V G (ℓ + 9) CH CF np K OB rad T pOut XO (ℓ + 10)))))))

/-- The time of the chain after the five cells. -/
def sr2lnkrpdTc (G Kc t nT nF Pc tt : ℕ) : ℕ :=
  300 + sr2lnkrexmLdT nT nF + sr2lnkrekyTB t G Kc (15 + 15 * (G + 1)) + 30 * Pc + tt

/-- The time of the chain (the pair-level time `tt`, the cells `nT, nF`, `Pc`). -/
def sr2lnkrpdTg (G Kc t nT nF Pc tt : ℕ) : ℕ := 450 + sr2lnkrpdTc G Kc t nT nF Pc tt



namespace Sr2lnkrexG

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {Y : Sr2lnkdSplit Γ}
  {FT FF FI FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} {wm : ℕ}
  {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ} {P t : ℕ} {V : Sr2lnkreceLv}
  {G : Sr2lnkreaiL} {X CH np K OB rad FR TB : ℕ} {pre T : List ℕ}
  {POOL LO nR nJ Lm : ℕ} {lo xj : ℕ → ℕ} {XO : ℕ} {ee : ℕ → ℕ → ℕ} {E Q r : ℕ}
  {lz CF Bq QM pOut : ℕ}

theorem sr2lnkrpd_H_restrict {env xs : List ℕ} {Kc : ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν (env ++ xs) P t Kc ks) (h1 : Λ.lP < env.length)
    (h2 : Λ.lt < env.length) (h3 : Λ.lK < env.length) :
    Sr2lnkrexrH Λ W S PB D ν env P t Kc ks :=
  { H with
    lP := h1, lt := h2, lK := h3
    vP := by rw [← sr2lnkrexm_getD_left xs h1]; exact H.vP
    vt := by rw [← sr2lnkrexm_getD_left xs h2]; exact H.vt
    vK := by rw [← sr2lnkrexm_getD_left xs h3]; exact H.vK }

set_option maxHeartbeats 8000000 in
/-- **The globals chain** evaluates the pair-level expression. -/
theorem glob {M ℓ : ℕ}
    (k : Sr2lnkreprK Y FT FF FI FA Λ ks wm W S PB D ν
      (env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t] ++ [sr2lnktNI Y t] ++ [r] ++
        [sr2lnkbrPc Γ t] ++ [Q] ++ [0])
      P t V G X CH np K OB rad FR TB pre T POOL LO nR nJ Lm lo xj XO ee E Q r lz CF Bq QM pOut)
    (hℓ : env.length = ℓ) (hlP : Λ.lP < ℓ) (hvP : env.getD Λ.lP 0 = P)
    (hS : P + (M + 14) < S) (hWP : ((P + (M + 14) : ℕ) : ℤ) ≤ W)
    (c1 : ν (P + (M + 2)) = t) (c2 : ν (P + (M + 3)) = Γ.Kc) (c3 : ν (P + (M + 9)) = Y.nTag t)
    (c4 : ν (P + (M + 11)) = Y.nFam t) (c5 : ν (P + (M + 14)) = Y.nBlk t)
    (hlt : Λ.lt = ℓ) (hlK : Λ.lK = ℓ + 1) (lT : V.lnT = ℓ + 2) (lF : V.lnF = ℓ + 3)
    (lB : V.lnB = ℓ + 4) (lI : G.lnI = ℓ + 5) (lr : G.lr = ℓ + 6) (lC : G.lC = ℓ + 8)
    (lzz : lz = ℓ + 9) (hr : r = 1) (hQ : Q = 2 ^ sr2lnkbrPc Γ t)
    (hWg : ((P + (M + 14) + t + Γ.Kc + Y.nTag t + Y.nFam t + Y.nBlk t +
      16 * (Y.nTag t + Y.nFam t + 2) + 2 ^ sr2lnkbrPc Γ t + sr2lnkbrPc Γ t + 1 : ℕ) : ℤ) ≤ W)
    (hW : ((sr2lnkreW (np * K) 1 (np * K + 1) (sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM + 1) :
      ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrpdE Y FT FF FI FA Λ V G CH CF np K OB rad T pOut XO M ℓ) env
      (sr2lnkreVal 1 (np * K + 1)
        (fun i => (sr2lnkrePair
            (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) pre)
            (sr2lnkreprV Y t T np K OB rad pOut ee Q r lo xj nR nJ (i / K) (i % K) [])))
        (np * K))
      (sr2lnkrpdTg Λ.G Γ.Kc t (Y.nTag t) (Y.nFam t) (sr2lnkbrPc Γ t)
        (sr2lnkrefrT (np * K) (np * K + 1)
          (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K))
          (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K)))) := by
  subst hℓ
  subst hr hQ lzz
  have hZ := k.hZ
  have hPB : PB + D ≤ P := k.H.kB
  have hwn : ∀ n : ℕ, n ≤ P + (M + 14) + t + Γ.Kc + Y.nTag t + Y.nFam t + Y.nBlk t +
      16 * (Y.nTag t + Y.nFam t + 2) + 2 ^ sr2lnkbrPc Γ t + sr2lnkbrPc Γ t + 1 → (n : ℤ) ≤ W :=
    fun n hn => le_trans (by exact_mod_cast hn) hWg
  have e5 : env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t] =
      env ++ [t, Γ.Kc, Y.nTag t, Y.nFam t, Y.nBlk t] := by simp
  have l5 : (env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t]).length =
      env.length + 5 := by simp
  have g5 : ∀ i, i < 5 → (env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t]).getD
      (env.length + i) 0 = [t, Γ.Kc, Y.nTag t, Y.nFam t, Y.nBlk t].getD i 0 := fun i _ => by
    rw [e5]; exact sr2lnkrexm_getD_app _ _ _
  have hp2 : 0 < 2 ^ sr2lnkbrPc Γ t := by positivity
  have hnI := sr2lnkrpd_nI Y hZ t
  have hFpos := sr2lnkrpd_nFam_pos Y t
  -- the chain after the five cells
  have hb : Sr2lnkrexG W S PB D ν
      (.lett (sr2lnkrexmLdiv (env.length + 5) (.v (env.length + 2)) (.v (env.length + 3)))
        (.lett (.c 1) (.lett (sr2lnkreqbPcE Γ (env.length + 7) Λ) (.lett (.pow2 (.v (env.length + 7)))
          (.lett (.c 0) (sr2lnkrtpE Y FT FF FI FA Λ V G (env.length + 9) CH CF np K OB rad T pOut XO
            (env.length + 10)))))))
      (env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t])
      (sr2lnkreVal 1 (np * K + 1)
        (fun i => (sr2lnkrePair
            (sr2lnkreprV Y t T np K OB rad pOut ee (2 ^ sr2lnkbrPc Γ t) 1 lo xj nR nJ (i / K) (i % K) pre)
            (sr2lnkreprV Y t T np K OB rad pOut ee (2 ^ sr2lnkbrPc Γ t) 1 lo xj nR nJ (i / K) (i % K) [])))
        (np * K))
      (sr2lnkrpdTc Λ.G Γ.Kc t (Y.nTag t) (Y.nFam t) (sr2lnkbrPc Γ t)
        (sr2lnkrefrT (np * K) (np * K + 1)
          (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K))
          (sr2lnkreprT (sr2lnkreprTA Y FT FF FI FA Λ wm t X CH CF T nR nJ QM E) (np * K)))) := by
    set E5 := env ++ [t] ++ [Γ.Kc] ++ [Y.nTag t] ++ [Y.nFam t] ++ [Y.nBlk t] with hE5
    have gl : ∀ {xs : List ℕ} {i : ℕ}, i < E5.length → (E5 ++ xs).getD i 0 = E5.getD i 0 :=
      fun hi => sr2lnkrexm_getD_left _ hi
    have gT : Sr2lnkrexG W S PB D ν (.v (env.length + 2)) E5 (Y.nTag t) 15 :=
      vat (by omega) (by rw [g5 2 (by norm_num)]; rfl) (hwn _ (by omega))
    have gF : Sr2lnkrexG W S PB D ν (.v (env.length + 3)) (E5 ++ [Y.nTag t]) (Y.nFam t) 15 :=
      vat (by simp; omega) (by rw [gl (by omega), g5 3 (by norm_num)]; rfl) (hwn _ (by omega))
    have gdiv := ldiv (ℓ := env.length + 5) (by omega) gT gF hFpos (hwn _ (by omega))
    rw [hnI] at gdiv
    -- the final environment
    have ef : E5 ++ [sr2lnktNI Y t] ++ [1] ++ [sr2lnkbrPc Γ t] ++ [2 ^ sr2lnkbrPc Γ t] ++ [0] =
        (E5 ++ [sr2lnktNI Y t] ++ [1]) ++ [sr2lnkbrPc Γ t, 2 ^ sr2lnkbrPc Γ t, 0] := by simp
    have lf : (E5 ++ [sr2lnktNI Y t] ++ [1]).length = env.length + 7 := by simp [hE5]
    have Hf : Sr2lnkrexrH Λ W S PB D ν (E5 ++ [sr2lnktNI Y t] ++ [1]) P t Γ.Kc ks :=
      sr2lnkrpd_H_restrict (xs := [sr2lnkbrPc Γ t, 2 ^ sr2lnkbrPc Γ t, 0]) (by rw [← ef]; exact k.H)
        (by omega) (by omega) (by omega)
    have hGe := k.HF.G
    have hBq' : ∀ g < sr2lnklG ent, Γ.fT g + Γ.oT g ≤ Bq := fun g hg => by
      have := k.hBq g hg; omega
    have hWq' : ((t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent + Bq : ℕ) : ℤ) ≤ W := by
      have hn : t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent + Bq ≤
          t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + Bq := by
        by_cases hG : sr2lnklG ent = 0
        · rw [hG]; simp
        · have h1 : 1 ≤ CF := by
            have := k.hCF 0 (by omega); have := Nat.one_le_two_pow (n := Γ.ch 0); omega
          have := Nat.le_mul_of_pos_right (sr2lnklG ent) (show 0 < CF by omega)
          omega
      exact le_trans (by exact_mod_cast hn) k.hWq
    have gpc := pc (ent := ent) (Γ := Γ) (Y := Y) (FT := FT) (FF := FF) (FI := FI) k.HF Hf lf hBq' hWq'
    have gpc' : Sr2lnkrexG W S PB D ν (sr2lnkreqbPcE Γ (env.length + 7) Λ)
        (E5 ++ [sr2lnktNI Y t] ++ [1]) (sr2lnkbrPc Γ t)
        (sr2lnkrekyTB t Λ.G Γ.Kc (15 + 15 * (Λ.G + 1))) := by
      have e : 15 + 15 * (Λ.G + 1) = 15 + 15 * (sr2lnklG ent + 1) := by rw [hGe]
      rw [e]; exact gpc
    have gP7 : Sr2lnkrexG W S PB D ν (.v (env.length + 7))
        (E5 ++ [sr2lnktNI Y t] ++ [1] ++ [sr2lnkbrPc Γ t]) (sr2lnkbrPc Γ t) 15 :=
      vat (by simp [hE5]) (by
        rw [show E5 ++ [sr2lnktNI Y t] ++ [1] ++ [sr2lnkbrPc Γ t] =
          E5 ++ [sr2lnktNI Y t, 1, sr2lnkbrPc Γ t] by simp]
        rw [show env.length + 7 = E5.length + 2 by simp [hE5]]
        rw [sr2lnkrexm_getD_app]; rfl) (hwn _ (by omega))
    have gQ := pow2 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) gP7
      (hwn _ (by omega))
    have g0 : Sr2lnkrexG W S PB D ν (.c 0)
        (E5 ++ [sr2lnktNI Y t] ++ [1] ++ [sr2lnkbrPc Γ t] ++ [2 ^ sr2lnkbrPc Γ t]) 0 10 :=
      c (by have := gdiv.le; have := hwn 0 (by omega); omega)
    have gtop := top k (ℓ := env.length + 10) (by simp [hE5]) hW
    have g1 : Sr2lnkrexG W S PB D ν (.c 1) (E5 ++ [sr2lnktNI Y t]) 1 10 :=
      c (by have := hwn 1 (by omega); omega)
    have r4 := lett g0 gtop
    have r3 := lett gQ r4
    have r2 := lett gpc' r3
    have r1 := lett g1 r2
    have r0 := lett gdiv r1
    refine r0.mono ?_
    unfold sr2lnkrpdTc
    omega
  have := pre5 (env := env) (lP := Λ.lP) (o1 := M + 2) (o2 := M + 3) (o3 := M + 9) (o4 := M + 11)
    (o5 := M + 14) (B := M + 14) (hlP := by omega) hvP hPB hS hWP (by omega) (by omega)
    (by omega) (by omega) (by omega) c1 c2 c3 c4 c5 (hwn t (by omega)) (hwn Γ.Kc (by omega))
    (hwn (Y.nTag t) (by omega)) (hwn (Y.nFam t) (by omega)) (hwn (Y.nBlk t) (by omega)) hb
  refine this.mono ?_
  unfold sr2lnkrpdTg
  omega

end Sr2lnkrexG

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Nested kind RAM pe: the bundle (`ModSr2LayNestedKindRamPeBd`)

Prefix `sr2lnkrpd`. Builds `Sr2lnkreprK` at the final environment of `sr2lnkrpdE`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Consts

variable (L : Sr2LaySpec) (nc : ℕ)

/-- The individual family (`nk = 2`): `hi, yi`. -/
def sr2lnkrpdFI : Sr2lnkrexrF where
  nk := 2
  wl := (List.range (2 * L.nb)).map fun i =>
    if i % 2 = 0 then sr2lnkreHi L nc (i / 2) else sr2lnkreYi L nc (i / 2)

/-- The radix layout of the pe: `ℓ` is the argument count (the param block pointer is the last
argument), `t, Kc` are the cells at `ℓ, ℓ + 1`. -/
def sr2lnkrpdΛ (ℓ : ℕ) : Sr2lnkrexrL where
  G := L.nb
  kOff := sr2lnkrmM L.nb + 32
  lP := ℓ - 1
  lt := ℓ
  lK := ℓ + 1

/-- The levels of the global values (`nTag, nFam, nBlk` at `ℓ + 2 …`; `|pre|, FR` at `14, 15`). -/
def sr2lnkrpdV (ℓ : ℕ) : Sr2lnkreceLv where
  lκ := 0
  lj := 0
  lj' := 0
  lTj := 0
  lTj' := 0
  ls := 0
  lg := 0
  lc := 0
  lnT := ℓ + 2
  lnF := ℓ + 3
  lnB := ℓ + 4
  lpl := 14
  lFR := 15
  lp := 0
  lα := 0

/-- The levels of the other globals. -/
def sr2lnkrpdG (ℓ : ℕ) : Sr2lnkreaiL where
  lnI := ℓ + 5
  lPO := 12
  lLO := 9
  lnR := 1
  lnJ := 3
  lC := ℓ + 8
  lr := ℓ + 6
  lP6 := 0


theorem sr2lnkrpdFI_w {g q : ℕ} (hg : g < L.nb) (hq : q < 2) :
    (sr2lnkrpdFI L nc).w g q = if q = 0 then sr2lnkreHi L nc g else sr2lnkreYi L nc g := by
  unfold Sr2lnkrexrF.w sr2lnkrpdFI
  dsimp only
  rw [sr2lnkre_getD_map (by omega)]
  obtain ⟨h1, h2⟩ := sr2lnkre_idx2 (g := g) hq
  simp only [h1, h2]

theorem sr2lnkrpdFI_le {y : ℕ} (h : y ∈ (sr2lnkrpdFI L nc).wl) : y ≤ sr2lnkreWm L nc := by
  obtain ⟨i, hi, rfl⟩ := sr2lnkre_mem_map h
  have hg : i / 2 < L.nb := by omega
  split_ifs
  · exact (sr2lnkre_hy_le L nc hg).1
  · exact (sr2lnkre_hy_le L nc hg).2

/-- The maximum of a list. -/
def sr2lnkrpdMx : List ℕ → ℕ
  | [] => 0
  | a :: l => max a (sr2lnkrpdMx l)

theorem sr2lnkrpdMx_le {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ sr2lnkrpdMx l
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (sr2lnkrpdMx_le h).trans (le_max_right _ _)

/-- **The single word bound** of the pe (a maximum: the address terms contain `P`): every word field of the bundle and of the chain, summed. -/
def sr2lnkrpdWtot {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CH np K OB rad FR TB : ℕ) (pre T : List ℕ)
    (POOL LO nR nJ Lm P XO M E Q r CF Bq QM pOut : ℕ) : ℕ :=
  sr2lnkrpdMx [
    16 * sr2lnkretxM (t * Λ.G * Γ.Kc * 2) Γ.Kc Λ.G t FT.wl.length FF.wl.length
      FI.wl.length wm (sr2lnkretxBT Y t).prod (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X,
    (Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + FR + pre.length +
      rad + np + K + 4),
    (sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod,
    (sr2lnklG ent * CH * CH + OB),
    ((TB + 1) ^ (t * Λ.G * Γ.Kc) + t + Λ.G + Γ.Kc + 2 + TB + T.length),
    (sr2lnkremsW nR nJ LO POOL Lm + Y.nTag t),
    16 * sr2lnkrefkM (t * Λ.G * Γ.Kc) Γ.Kc Λ.G t FT.wl.length FA.wl.length wm
      (sr2lnkretxBT Y t).prod (sr2lnkrefkBA (Γ := Γ) t).prod X,
    (2 * sr2lnkreprB E Q Q r (nJ * (nR * Lm)) + 1 + (P + XO + 6 * np) + 15),
    (X * X * X * (sr2lnkreprB E Q Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2),
    (t * Λ.G * Γ.Kc * Bq + t + Λ.G + Γ.Kc + 2 + sr2lnklG ent * CF + Bq),
    (2 ^ QM + QM + 1),
    (sr2lnklG ent * CH * CF + OB),
    (2 * sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) + 1 + (P + XO + 6 * np) + 15),
    (X * X * X * (sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) *
      (TB + 1) ^ (sr2lnkecBlocks Γ t).length) + X + 2),
    (np * K + K + 1 + P + XO + 6 * np + 100),
    (X * (X * (X * (sr2lnkreprB E Q Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) +
      X * (X * (X * (sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) *
        (TB + 1) ^ (sr2lnkecBlocks Γ t).length))) + pOut + np + 1),
    (P + (M + 14) + t + Γ.Kc + Y.nTag t + Y.nFam t + Y.nBlk t +
      16 * (Y.nTag t + Y.nFam t + 2) + 2 ^ sr2lnkbrPc Γ t + sr2lnkbrPc Γ t + 1),
    sr2lnkreW (np * K) 1 (np * K + 1) (sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM + 1)]

end Consts

section Bundle

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "ΓΓ" => sr2lnkreΓ hk hL nc om η N es
local notation "ZZ" => sr2lnkreZ hk hL nc om η N es
local notation "tt" => sr2lnksT L nc η N es

set_option maxHeartbeats 8000000 in
/-- **The bundle** at the final environment of `sr2lnkrpdE`. -/
theorem sr2lnkrpd_bundle (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ ν : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} (π : Fin numJ → Fin nP)
    {POOL SLOTS PB D P FR ℓ : ℕ} (pre : List ℕ) (env0 : List ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS PB)
    -- constants (chosen by the caller) and their pure size hypotheses
    (X CH OB CF Bq QM E TB Lm rad : ℕ) (T : List ℕ)
    (hFX : (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ X)
    (hIX : sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤ X)
    (hOB : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), (sr2lnkreΓ hk hL nc om η N es).oT g ≤ OB)
    (hCH : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), 2 ^ (sr2lnkreΓ hk hL nc om η N es).ch g ≤ CH)
    (hTB : ∀ y ∈ T, y ≤ TB)
    (hxX : ∀ j : Fin numJ, (π j).val ≤ X)
    (hLm : csr.lOff (numR * numJ) ≤ Lm)
    (hE : ∀ p < L.np, ∀ i < 6, sr2lnkrewxE S L N es p i ≤ E)
    (hCF : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), 2 ^ (sr2lnkreΓ hk hL nc om η N es).ch g ≤ CF)
    (hBq : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
      (sr2lnkreΓ hk hL nc om η N es).fT g + (sr2lnkreZ hk hL nc om η N es).bW g +
        ((sr2lnkreΓ hk hL nc om η N es).oT g + (sr2lnkreΓ hk hL nc om η N es).oS g) ≤ Bq)
    (hQM : ∀ κ' < (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
      sr2lnkreaQBF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ' ≤ QM)
    (hKc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hRV : numR < (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    -- the memory and the environment
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a)
    (hseg : Seg ν P (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es))
    (hD : PB + D ≤ P) (hPS : P + sr2lnkrmNp L.nb (6 * L.np) ≤ lim.space)
    (hSW : (lim.space : ℤ) ≤ lim.word)
    (hlen : env0.length = ℓ) (hℓ : 18 ≤ ℓ)
    (e1 : env0.getD 1 0 = numR) (e3 : env0.getD 3 0 = numJ) (e9 : env0.getD 9 0 = csr.L_OFF)
    (e12 : env0.getD 12 0 = POOL) (e14 : env0.getD 14 0 = pre.length) (e15 : env0.getD 15 0 = FR)
    (eP : env0.getD (ℓ - 1) 0 = P)
    -- the pe hypotheses
    (hdig : Sr2lcDigitsAt μ FR pre) (hFR : FR + pre.length ≤ PB)
    (hv : ∀ x ∈ pre, x < rad)
    (hWtot : (sr2lnkrpdWtot (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      (sr2lnksT L nc η N es) X CH L.np (sr2lnkesK L) OB rad FR TB pre T POOL csr.L_OFF numR numJ Lm P
      (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) E (2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)) 1 CF Bq QM (L.np - 1) : ℕ) ≤ lim.word) :
    Sr2lnkreprK (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ)
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkreWm L nc) (lim.word : ℤ) lim.space PB D ν
      (env0 ++ [sr2lnksT L nc η N es] ++ [(sr2lnkreΓ hk hL nc om η N es).Kc] ++
        [(sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)] ++
        [(sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)] ++
        [(sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)] ++
        [sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++ [1] ++
        [sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++
        [2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++ [0])
      P (sr2lnksT L nc η N es) (sr2lnkrpdV ℓ) (sr2lnkrpdG ℓ) X CH L.np (sr2lnkesK L) OB rad FR TB
      pre T POOL csr.L_OFF numR numJ Lm
      (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
      (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) (sr2lnkrmX L.nb)
      (sr2lnkrewxE S L N es) E (2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es))
      1 (ℓ + 9) CF Bq QM (L.np - 1) := by
  have hnb := hL.nb_pos
  obtain ⟨hpool, -, -, -, -, -, -, -⟩ := hpre.pool
  have hbelow := hpre.room.below
  have hpb := hpre.pool_below
  have eF : (env0 ++ [sr2lnksT L nc η N es] ++ [(sr2lnkreΓ hk hL nc om η N es).Kc] ++
        [(sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)] ++
        [(sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)] ++
        [(sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)] ++
        [sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++ [1] ++
        [sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++
        [2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)] ++ [0]) =
      env0 ++ [sr2lnksT L nc η N es, (sr2lnkreΓ hk hL nc om η N es).Kc,
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es),
        sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es), 1,
        sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es),
        2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es), 0] := by simp
  rw [eF]
  have lenF : (env0 ++ [tt, (ΓΓ).Kc, (ZZ).nTag tt, (ZZ).nFam tt, (ZZ).nBlk tt, sr2lnktNI ZZ tt, 1,
      sr2lnkbrPc ΓΓ tt, 2 ^ sr2lnkbrPc ΓΓ tt, 0]).length = ℓ + 10 := by simp [hlen]
  have gL : ∀ i, i < ℓ → (env0 ++ [tt, (ΓΓ).Kc, (ZZ).nTag tt, (ZZ).nFam tt, (ZZ).nBlk tt, sr2lnktNI ZZ tt,
      1, sr2lnkbrPc ΓΓ tt, 2 ^ sr2lnkbrPc ΓΓ tt, 0]).getD i 0 = env0.getD i 0 := fun i hi =>
    sr2lnkrexm_getD_left _ (by omega)
  have gR : ∀ i, i < 10 → (env0 ++ [tt, (ΓΓ).Kc, (ZZ).nTag tt, (ZZ).nFam tt, (ZZ).nBlk tt,
      sr2lnktNI ZZ tt, 1, sr2lnkbrPc ΓΓ tt, 2 ^ sr2lnkbrPc ΓΓ tt, 0]).getD (ℓ + i) 0 =
      [tt, (ΓΓ).Kc, (ZZ).nTag tt, (ZZ).nFam tt, (ZZ).nBlk tt, sr2lnktNI ZZ tt, 1,
        sr2lnkbrPc ΓΓ tt, 2 ^ sr2lnkbrPc ΓΓ tt, 0].getD i 0 := fun i _ => by
    rw [← hlen]; exact sr2lnkrexm_getD_app _ _ _
  have wf : ∀ n : ℕ, n ≤ sr2lnkrpdWtot ZZ (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      tt X CH L.np (sr2lnkesK L) OB rad FR TB pre T POOL csr.L_OFF numR numJ Lm P
      (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) E (2 ^ sr2lnkbrPc ΓΓ tt) 1 CF Bq QM (L.np - 1) →
      (n : ℤ) ≤ lim.word := fun n hn => le_trans (Nat.cast_le.2 hn) hWtot
  have hKsLe := (ΓΓ).ks_le
  have hV := sr2lnkrfPB_vals hk hL nc om hη (sr2lnkrewx_ok L) hdom
  have hNp : ∀ i, i < sr2lnkrmNp L.nb (6 * L.np) → i < (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es).length := fun i hi => by
    rw [sr2lnkrfPar_length]; exact hi
  have cell : ∀ i, i < sr2lnkrmNp L.nb (6 * L.np) →
      ν (P + i) = (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es).getD i 0 := fun i hi =>
    sr2lnkrf_seg_get hseg (hNp i hi)
  have hMN : sr2lnkrmNp L.nb (6 * L.np) = 39 + 2 * L.nb + 6 * L.np := rfl
  have hMm : sr2lnkrmM L.nb = 7 + L.nb := rfl
  have hMx : sr2lnkrmX L.nb = 39 + 2 * L.nb := rfl
  have hHZ : ∀ g, (ZZ).hi g ≤ (ΓΓ).tg g ∧ (ZZ).yi g ≤ (ΓΓ).ch g :=
    fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g
  have lm : ∀ idx ≤ numR * numJ, csr.lOff idx ≤ csr.lOff (numR * numJ) := by
    intro idx hidx
    induction' h : numR * numJ - idx with d ih generalizing idx
    · have : idx = numR * numJ := by omega
      rw [this]
    · have := csr.hlOff_mono idx (by omega)
      have ih' := ih (idx + 1) (by omega) (by omega)
      omega
  have hlz' : (env0 ++ [tt, (ΓΓ).Kc, (ZZ).nTag tt, (ZZ).nFam tt, (ZZ).nBlk tt, sr2lnktNI (ZZ) tt, 1,
      sr2lnkbrPc (ΓΓ) tt, 2 ^ sr2lnkbrPc (ΓΓ) tt, 0]).getD (ℓ + 9) 0 = 0 := by
    rw [gR 9 (by norm_num)]; rfl
  exact {
    hZ := hHZ
    HF := {
      G := sr2lnkre_G nc η N es
      nT := rfl
      nF := rfl
      nI := rfl
      wT := fun g hg q hq => by
        rw [sr2lnkreFT_w L nc hg hq]; rfl
      wF := fun g hg q hq => by
        rw [sr2lnkreFF_w L nc hg hq]; rfl
      wI := fun g hg q hq => by
        rw [sr2lnkrpdFI_w L nc hg hq]; rfl
      ks := fun _ _ => rfl
      mT := fun y hy => sr2lnkreFT_le nc hy
      mF := fun y hy => sr2lnkreFF_le nc hy
      mI := fun y hy => sr2lnkrpdFI_le L nc hy }
    HA := ⟨sr2lnkre_G nc η N es, rfl, (sr2lnkre_FA_H hk hL nc om η N es).wA,
      (sr2lnkre_FA_H hk hL nc om η N es).ks, (sr2lnkre_FA_H hk hL nc om η N es).mA⟩
    H := {
      lP := by show ℓ - 1 < _; rw [lenF]; omega
      lt := by show ℓ < _; rw [lenF]; omega
      lK := by show ℓ + 1 < _; rw [lenF]; omega
      vP := by show List.getD _ (ℓ - 1) 0 = _; rw [gL (ℓ - 1) (by omega)]; exact eP
      vt := by show List.getD _ (ℓ + 0) 0 = _; rw [gR 0 (by norm_num)]; rfl
      vK := by show List.getD _ (ℓ + 1) 0 = _; rw [gR 1 (by norm_num)]; rfl
      hks := fun g hg => by
        have hg' : g < L.nb := hg
        have hl : sr2lnkrmM L.nb + 32 + g < sr2lnkrmNp L.nb (6 * L.np) := by
          rw [hMN, hMm]; omega
        have e := cell _ hl
        rw [show P + ((sr2lnkrpdΛ L ℓ).kOff + g) = P + (sr2lnkrmM L.nb + 32 + g) from rfl, e,
          (hV.ks ⟨g, hg'⟩)]
        rw [sr2lnks_geo_ks]; simp [sr2lnklmKs, hg']
      kS := by show P + (sr2lnkrmM L.nb + 32) + L.nb ≤ _; omega
      kB := hD
      Kc0 := hKc0
      ksle := fun g _ => hKsLe g
      SW := hSW }
    lnT := by show ℓ + 2 < _; rw [lenF]; omega
    lnF := by show ℓ + 3 < _; rw [lenF]; omega
    lnB := by show ℓ + 4 < _; rw [lenF]; omega
    lpl := by show 14 < _; rw [lenF]; omega
    lFR := by show 15 < _; rw [lenF]; omega
    lnI := by show ℓ + 5 < _; rw [lenF]; omega
    lPO := by show 12 < _; rw [lenF]; omega
    lLO := by show 9 < _; rw [lenF]; omega
    lnR := by show 1 < _; rw [lenF]; omega
    lnJ := by show 3 < _; rw [lenF]; omega
    lC := by show ℓ + 8 < _; rw [lenF]; omega
    lr := by show ℓ + 6 < _; rw [lenF]; omega
    vnT := by show List.getD _ (ℓ + 2) 0 = _; rw [gR 2 (by norm_num)]; rfl
    vnF := by show List.getD _ (ℓ + 3) 0 = _; rw [gR 3 (by norm_num)]; rfl
    vnB := by show List.getD _ (ℓ + 4) 0 = _; rw [gR 4 (by norm_num)]; rfl
    vpl := by show List.getD _ (14) 0 = _; rw [gL 14 (by omega)]; exact e14
    vFR := by show List.getD _ (15) 0 = _; rw [gL 15 (by omega)]; exact e15
    vnI := by show List.getD _ (ℓ + 5) 0 = _; rw [gR 5 (by norm_num)]; rfl
    vPO := by show List.getD _ (12) 0 = _; rw [gL 12 (by omega)]; exact e12
    vLO := by show List.getD _ (9) 0 = _; rw [gL 9 (by omega)]; exact e9
    vnR := by show List.getD _ (1) 0 = _; rw [gL 1 (by omega)]; exact e1
    vnJ := by show List.getD _ (3) 0 = _; rw [gL 3 (by omega)]; exact e3
    vC := by show List.getD _ (ℓ + 8) 0 = _; rw [gR 8 (by norm_num)]; rfl
    vr := by show List.getD _ (ℓ + 6) 0 = _; rw [gR 6 (by norm_num)]; rfl
    hFX := hFX
    hIX := hIX
    hOB := hOB
    hCH := hCH
    hdig := fun s hs => by rw [hν _ (Or.inl (by omega))]; exact hdig s hs
    hFB := hFR
    hFS := by omega
    hv := hv
    hTB := hTB
    hWv := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le List.mem_cons_self)
    hWd := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ List.mem_cons_self))
    hWk := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    hWO := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    hWB := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    hpool := fun j hj => by
      rw [hν _ (Or.inl (by omega)), dif_pos hj]; exact hpool ⟨j, hj⟩
    hxX := fun j hj => by simp only [dif_pos hj]; exact hxX ⟨j, hj⟩
    hPB := hpb
    hPS := by omega
    hlo := fun idx hidx => by
      have hb := hbelow (csr.L_OFF + idx)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      rw [hν _ (Or.inl hb), csr.hlOff_mem idx hidx]
      simp [hidx]
    hle := fun idx => by
      show (if idx ≤ numR * numJ then csr.lOff idx else 0) ≤ Lm
      split_ifs with h
      · exact le_trans (lm idx h) hLm
      · exact Nat.zero_le _
    hB := hbelow (csr.L_OFF + numR * numJ)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    hS := by
      have := hbelow (csr.L_OFF + numR * numJ)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
      omega
    hWm := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    hWt := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    hQ := Nat.one_le_two_pow
    hB6 := by omega
    hS6 := by omega
    hc := fun p hp i hi => by
      have hl : sr2lnkrmX L.nb + (6 * p + i) < sr2lnkrmNp L.nb (6 * L.np) := by
        rw [hMN, hMx]; omega
      rw [show P + (sr2lnkrmX L.nb + 6 * p) + i = P + (sr2lnkrmX L.nb + (6 * p + i)) by ring]
      exact (cell _ hl).trans (sr2lnkrewx_cell hk hL nc hη.le hdom hp hi)
    hE := fun p hp i hi => hE p hp i hi
    hWw := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
    hWs := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
    hlz := by omega
    hvz := hlz'
    hCF := hCF
    hBq := hBq
    hWq := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
    hQM := hQM
    hWp := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
    hWOo := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))
    hWwo := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))
    hWso := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))))
    hWi := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))))
    hWa := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))))) }

theorem sr2lnkrpd_glob (hη : 0 < η) (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ ν : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Limits} (π : Fin numJ → Fin nP)
    {POOL SLOTS PB D P FR ℓ : ℕ} (pre : List ℕ) (env0 : List ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS PB)
    -- constants (chosen by the caller) and their pure size hypotheses
    (X CH OB CF Bq QM E TB Lm rad : ℕ) (T : List ℕ)
    (hFX : (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ X)
    (hIX : sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤ X)
    (hOB : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), (sr2lnkreΓ hk hL nc om η N es).oT g ≤ OB)
    (hCH : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), 2 ^ (sr2lnkreΓ hk hL nc om η N es).ch g ≤ CH)
    (hTB : ∀ y ∈ T, y ≤ TB)
    (hxX : ∀ j : Fin numJ, (π j).val ≤ X)
    (hLm : csr.lOff (numR * numJ) ≤ Lm)
    (hE : ∀ p < L.np, ∀ i < 6, sr2lnkrewxE S L N es p i ≤ E)
    (hCF : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es), 2 ^ (sr2lnkreΓ hk hL nc om η N es).ch g ≤ CF)
    (hBq : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
      (sr2lnkreΓ hk hL nc om η N es).fT g + (sr2lnkreZ hk hL nc om η N es).bW g +
        ((sr2lnkreΓ hk hL nc om η N es).oT g + (sr2lnkreΓ hk hL nc om η N es).oS g) ≤ Bq)
    (hQM : ∀ κ' < (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es),
      sr2lnkreaQBF (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ' ≤ QM)
    (hKc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hRV : numR < (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    -- the memory and the environment
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a)
    (hseg : Seg ν P (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es))
    (hD : PB + D ≤ P) (hPS : P + sr2lnkrmNp L.nb (6 * L.np) ≤ lim.space)
    (hSW : (lim.space : ℤ) ≤ lim.word)
    (hlen : env0.length = ℓ) (hℓ : 18 ≤ ℓ)
    (e1 : env0.getD 1 0 = numR) (e3 : env0.getD 3 0 = numJ) (e9 : env0.getD 9 0 = csr.L_OFF)
    (e12 : env0.getD 12 0 = POOL) (e14 : env0.getD 14 0 = pre.length) (e15 : env0.getD 15 0 = FR)
    (eP : env0.getD (ℓ - 1) 0 = P)
    -- the pe hypotheses
    (hdig : Sr2lcDigitsAt μ FR pre) (hFR : FR + pre.length ≤ PB)
    (hv : ∀ x ∈ pre, x < rad)
    (hWtot : (sr2lnkrpdWtot (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      (sr2lnksT L nc η N es) X CH L.np (sr2lnkesK L) OB rad FR TB pre T POOL csr.L_OFF numR numJ Lm P
      (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) E (2 ^ sr2lnkbrPc (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)) 1 CF Bq QM (L.np - 1) : ℕ) ≤ lim.word) :
    Sr2lnkrexG (lim.word : ℤ) lim.space PB D ν
      (sr2lnkrpdE (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkreFA L nc)
        (sr2lnkrpdΛ L ℓ) (sr2lnkrpdV ℓ) (sr2lnkrpdG ℓ) CH CF L.np (sr2lnkesK L) OB rad T (L.np - 1)
        (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) ℓ) env0
      (sr2lnkreVal 1 (L.np * sr2lnkesK L + 1)
        (fun i => (sr2lnkrePair
            (sr2lnkreprV (ZZ) tt T L.np (sr2lnkesK L) OB rad (L.np - 1) (sr2lnkrewxE S L N es)
              (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
              (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
              (i / sr2lnkesK L) (i % sr2lnkesK L) pre)
            (sr2lnkreprV (ZZ) tt T L.np (sr2lnkesK L) OB rad (L.np - 1) (sr2lnkrewxE S L N es)
              (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
              (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
              (i / sr2lnkesK L) (i % sr2lnkesK L) [])))
        (L.np * sr2lnkesK L))
      (sr2lnkrpdTg (sr2lnkrpdΛ L ℓ).G (ΓΓ).Kc tt ((ZZ).nTag tt) ((ZZ).nFam tt) (sr2lnkbrPc (ΓΓ) tt)
        (sr2lnkrefrT (L.np * sr2lnkesK L) (L.np * sr2lnkesK L + 1)
          (sr2lnkreprT (sr2lnkreprTA (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc)
            (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) tt X CH CF T numR numJ QM E)
            (L.np * sr2lnkesK L))
          (sr2lnkreprT (sr2lnkreprTA (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc)
            (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) tt X CH CF T numR numJ QM E)
            (L.np * sr2lnkesK L)))) := by
  have k := sr2lnkrpd_bundle hk hL nc om hη hdom csr π pre env0 hpre X CH OB CF Bq QM E TB Lm rad T
    hFX hIX hOB hCH hTB hxX hLm hE hCF hBq hQM hKc0 hRV hν hseg hD hPS hSW hlen hℓ e1 e3 e9 e12
    e14 e15 eP hdig hFR hv hWtot
  have hV := sr2lnkrfPB_vals hk hL nc om hη (sr2lnkrewx_ok L) hdom
  have hMN : sr2lnkrmNp L.nb (6 * L.np) = 39 + 2 * L.nb + 6 * L.np := rfl
  have hMm : sr2lnkrmM L.nb = 7 + L.nb := rfl
  have hMx : sr2lnkrmX L.nb = 39 + 2 * L.nb := rfl
  have cell : ∀ i, i < sr2lnkrmNp L.nb (6 * L.np) →
      ν (P + i) = (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es).getD i 0 := fun i hi =>
    sr2lnkrf_seg_get hseg (by rw [sr2lnkrfPar_length]; exact hi)
  have wf : ∀ n : ℕ, n ≤ sr2lnkrpdWtot (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      tt X CH L.np (sr2lnkesK L) OB rad FR TB pre T POOL csr.L_OFF numR numJ Lm P
      (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) E (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 CF Bq QM (L.np - 1) →
      (n : ℤ) ≤ lim.word := fun n hn => le_trans (Nat.cast_le.2 hn) hWtot
  have hWi : ((L.np * sr2lnkesK L + sr2lnkesK L + 1 + P + sr2lnkrmX L.nb + 6 * L.np + 100 : ℕ) : ℤ) ≤
      lim.word := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))))
  have hWg := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))))))))
  have hWt := wf _ (by unfold sr2lnkrpdWtot; exact sr2lnkrpdMx_le (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))))))))
  exact Sr2lnkrexG.glob (M := sr2lnkrmM L.nb) (ℓ := ℓ) k hlen (by show ℓ - 1 < ℓ; omega) eP
    (by omega) (le_trans (by exact_mod_cast (by omega : P + (sr2lnkrmM L.nb + 14) ≤ _)) hWi)
    ((cell _ (by omega)).trans (hV.t))
    ((cell _ (by omega)).trans (hV.kc))
    ((cell _ (by omega)).trans (hV.ntag))
    ((cell _ (by omega)).trans (hV.nfam))
    ((cell _ (by omega)).trans (hV.nblk))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hWg hWt


end Bundle

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`: table value bounds (`ModSr2LayNestedKindRamFrDoneN2b`)

Prefix `sr2lnkrfd`. The final encoded values of the BIN, ROW and MID tables are below `nBin`, `nRow`, `nMid`
(`sr2lnkrfd_binV_lt`, `_rowV_lt`, `_midV_lt`), and the outer bin below `nOut` (`sr2lnkrfd_outer_lt`).
-/

namespace APSPResearch.Modular.SharedRows

section N2b

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnkrfd_outer_lt (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t numR nPv v a : ℕ) (hv : v < numR) (ha : a < nPv) :
    Γ.outerN fp t numR v a < Γ.PO t * ((numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1)) :=
  sr2lnkl_enc_hi_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)
    (sr2lnkl_enc_hi_lt (Sr2lnklGeo.ov_lt hv _) (Sr2lnklGeo.ov_lt ha _))

theorem sr2lnkrfd_binV_lt (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t numR nPv v a : ℕ) (hv : v < numR) (ha : a < nPv) :
    sr2lnkfEnc (sr2lnkrfdBs ent 0) t (Γ.outerN fp t numR v a) (sr2lnkrfdGd Γ 0 t v a) <
      Γ.PO t * ((numR / Γ.PV t + 1) * (nPv / Γ.PA t + 1)) * (sr2lnkfA ent).prod ^ t := by
  have e : sr2lnkrfdBs ent 0 = sr2lnkfA ent := by simp [sr2lnkrfdBs]
  rw [e]
  refine sr2lnkf_enc_lt (sr2lnkrfd_outer_lt Γ fp t numR nPv v a hv ha) ?_
  intro s hs g hg
  rw [sr2lnkf_lenA] at hg
  rw [Γ.hA g hg]
  simpa [sr2lnkrfdGd] using Γ.gAcu_lt t s g v a

theorem sr2lnkrfd_rowV_lt (t v a : ℕ) :
    sr2lnkfEnc (sr2lnkrfdBs ent 1) t (Γ.rpreN t v a) (sr2lnkrfdGd Γ 1 t v a) <
      Γ.PR t * (sr2lnkfC ent).prod ^ t := by
  have e : sr2lnkrfdBs ent 1 = sr2lnkfC ent := by simp [sr2lnkrfdBs]
  rw [e]
  refine sr2lnkf_enc_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _) ?_
  intro s hs g hg
  rw [sr2lnkf_lenC] at hg
  rw [Γ.hC g hg]
  simpa [sr2lnkrfdGd] using Γ.gCu_lt t s g v a

theorem sr2lnkrfd_midV_lt (t numJ nP j a v : ℕ) (hj : j < numJ) :
    sr2lnkfEnc (sr2lnkrfdBs ent 2) t (Γ.mpreN t (j / nP) a) (sr2lnkrfdGd Γ 2 t v a) <
      Γ.PM t * (numJ / nP / Γ.PJ t + 1) * (sr2lnkfB ent).prod ^ t := by
  have e : sr2lnkrfdBs ent 2 = sr2lnkfB ent := by simp [sr2lnkrfdBs]
  rw [e]
  refine sr2lnkf_enc_lt (sr2lnkl_enc_hi_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right hj.le)))) ?_
  intro s hs' g hg
  rw [sr2lnkf_lenB] at hg
  rw [Γ.hB g hg]
  simpa [sr2lnkrfdGd] using Γ.gAbu_lt hs' hg v a

theorem sr2lnkrfd_mpre_lt (t numJ nP j a : ℕ) (hj : j < numJ) :
    Γ.mpreN t (j / nP) a < Γ.PM t * (numJ / nP / Γ.PJ t + 1) :=
  sr2lnkl_enc_hi_lt (sr2lnkl_enc_lt (sr2lnklR_pos _ _) _)
    (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right hj.le)))

end N2b

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the BIN table (`ModSr2LayNestedKindRamFrDoneN2f`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vB_nums`**: the numeric hypotheses of `sr2lnkrfd_vB'` (with `M := S`).
-/

namespace APSPResearch.Modular.SharedRows

section N2f

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

theorem sr2lnkrfd_nktWd_le (g k : ℕ) (hg : g < L.nb) (hk3 : k < 3) :
    (sr2lnkreΓ hk hL nc om η N es).nktWd g k ≤ sr2lnkrfdWm L nc := by
  have h3 := Finset.single_le_sum (f := fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
      sr2lnksOT L nc g + sr2lnksOS L nc g + sr2lnksTG L nc g + sr2lnksCH L nc g +
      sr2lnksUS L nc g + sr2lnkreHi L nc g + sr2lnkreYi L nc g)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hg)
  unfold Sr2lnklGeo.nktWd sr2lnkrfdWm sr2lnkreWm
  show (if k = 0 then sr2lnksFT L nc g + sr2lnksFS L nc g else if k = 1 then
    sr2lnksOT L nc g + sr2lnksOS L nc g else sr2lnksUS L nc g) ≤ _
  split_ifs <;> omega

set_option maxHeartbeats 32000000 in
theorem sr2lnkrfd_vB_nums {W : ℤ} {S PB D PHI P X numR nPv V wm t Kc nT nF nB PA rad : ℕ} {ks : ℕ → ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hwm : wm = sr2lnkrfdWm L nc)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hSW : (S : ℤ) ≤ W)
    (hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W)
    (hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S)
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hV0 : 2 ^ sr2lnkrfdWm L nc ≤ V) (hVX : V ≤ X)
    (hOut : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
      ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) ≤ X)
    (hBin : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
      ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) *
      (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X) :
    (PHI + 11 < S) ∧
    (P + 3 < S) ∧
    (PHI + 11 < PB) ∧
    (∀ g < L.nb, ∀ k < 3, 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktWd g k ≤ V) ∧
    (((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * 2) Kc (sr2lnkreΛ L).G 2
      (sr2lnkrfdFO L nc).wl.length wm + t * (sr2lnkreΛ L).G * Kc * 2 + t * (sr2lnkreΛ L).G * Kc +
      t * (sr2lnkreΛ L).G + t + ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod + V : ℕ) : ℤ) ≤ W) ∧
    (((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFO L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkrfdFO L nc).nk (sr2lnkrfdFO L nc).wl.length wm +
      t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFO L nc).nk + t * (sr2lnkreΛ L).G * Kc +
      t * (sr2lnkreΛ L).G + t + ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod : ℕ) : ℤ) ≤ W) ∧
    (∀ v < numR, ∀ a < nPv, ((v / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      (numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 1) * (a / PA) : ℕ) : ℤ) ≤ W) ∧
    (∀ v < numR, ∀ a < nPv, ((((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) t Kc ks).prod *
      (v / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod +
      (numR / ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + 1) * (a / PA)) : ℕ) : ℤ) ≤ W) ∧
    (∀ v < numR, ∀ a < nPv, (((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a : ℕ) : ℤ) ≤ W) ∧
    (Sr2lnkrfdKH L nc om 0 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) wm P t X S) ∧
    (∀ v < numR, ∀ a < nPv,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
      ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a)
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 t v a) : ℕ) : ℤ) ≤ W) := by
  subst ht hKc hnT hnF hnB hks hPA hwm
  have hKH := sr2lnkrfd_KH_nums hk hL nc om (κ := 0) (by norm_num) hSW hZW hS
  have A := sr2lnkrfdZ2_at hk hL nc om (η := η) (N := N) (es := es) X
  n2at A
  have eO := sr2lnkrfd_hv_prod_PO hk hL nc om (η := η) (N := N) (es := es)
  have eV := sr2lnkrfd_hv_prod_PV hk hL nc om (η := η) (N := N) (es := es)
  have pO := (sr2lnkreΓ hk hL nc om η N es).PO_pos (sr2lnksT L nc η N es)
  have pV := (sr2lnkreΓ hk hL nc om η N es).PV_pos (sr2lnksT L nc η N es)
  generalize sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X = Z at *
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  have hnb := hL.nb_pos
  have uO := sr2lnkrfdFO_wl_length (L := L) nc
  have nkO : (sr2lnkrfdFO L nc).nk = 2 := rfl
  have e1 : (sr2lnkreΛ L).G = L.nb := rfl
  unfold sr2lnkrfdN2K at hS
  have cast : ∀ x : ℕ, x ≤ 4000 * Z → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hZW
  have hQ : ∀ v a, v < numR → a < nPv →
      v / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) +
        (numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
          (a / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) <
      (numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1) := fun v a hv ha =>
    sr2lnkl_enc_hi_lt (Sr2lnklGeo.ov_lt hv _) (Sr2lnklGeo.ov_lt ha _)
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hKH, ?_⟩
  · intro g hg k hk3
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (sr2lnkrfd_nktWd_le hk hL nc om g k hg hk3)) hV0
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [e1, uO]
    omega
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [e1, uO, nkO]
    omega
  · intro v hv a ha
    refine cast _ ?_
    have := hQ v a hv ha
    have h2 : (numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1) ≤ X :=
      le_trans (Nat.le_mul_of_pos_left _ pO) hOut
    rw [eV]
    omega
  · intro v hv a ha
    refine cast _ ?_
    have := hQ v a hv ha
    have h2 := Nat.mul_le_mul_left ((sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es)) this.le
    rw [eO, eV]
    omega
  · intro v hv a ha
    have := sr2lnkrfd_outer_lt (sr2lnkreΓ hk hL nc om η N es) ((sr2lnkreZ hk hL nc om η N es).fp
      (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) numR nPv v a hv ha
    exact le_trans (Nat.cast_le.mpr (by omega)) hSW
  · intro v hv a ha
    have := sr2lnkrfd_binV_lt (sr2lnkreΓ hk hL nc om η N es) ((sr2lnkreZ hk hL nc om η N es).fp
      (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) numR nPv v a hv ha
    exact le_trans (Nat.cast_le.mpr (by omega)) hSW

end N2f

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the staging bundle (`ModSr2LayNestedKindRamFrDoneN2g`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_SvH_nums`**: the numeric hypotheses of `sr2lnkrfd_hSv'` (with `M := Sp`).
-/

namespace APSPResearch.Modular.SharedRows

section N2g

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 32000000 in
theorem sr2lnkrfd_SvH_nums {W : ℤ} {Wm : ℕ} {Sp PB D C P FR POOL X Dm OUT wm t Kc nT nF nB PA rad : ℕ}
    {ks dg : ℕ → ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hwm : wm = sr2lnkrfdWm L nc)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hdgφ : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (hSW : (Sp : ℤ) ≤ W)
    (hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W)
    (hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ Sp)
    (hFRO : FR + nB * (nT + nF) ≤ OUT) (hOC : OUT ≤ C) (hCB : C + 18 ≤ PB) (hPout : PB + D ≤ P)
    (hPO : POOL ≤ OUT) (hrad : rad ≤ Dm)
    (hDmA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Dm)
    (hXA : 2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hXT : ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hXF : ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hWm0 : sr2lnkreTbW L nc om ≤ Wm)
    (hWm1 : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ Wm)
    (hTb : sr2lnkreTbK L nc om Dm + Wm ≤ Sp) :
    (C + 17 < Sp) ∧
    (P + (sr2lnkrmM L.nb + 14) < Sp) ∧
    (t + Kc + nT + nF + nB ≤ Sp) ∧
    (Sr2lnkrtEdW5B W (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc) (sr2lnkreWO L nc)
      (sr2lnkreFV L nc) (sr2lnkreFA L nc) (sr2lnkreΛ L) t Kc ks X (wm) Sp Dm
      Wm (sr2lnkreTbR L nc)) ∧
    (P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Sp) ∧
    (∀ i < nB * (nT + nF), dg i ≤ Dm) ∧
    (POOL + 1 ≤ Sp) ∧
    (nT + nF + 2 * nB ≤ Sp) ∧
    (3 * nB + 8 ≤ Sp) ∧
    (((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFT L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W) ∧
    (((16 * sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) 0 Kc (sr2lnkreΛ L).G t
      (sr2lnkreFA L nc).wl.length 0 (wm) ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod 0 X :
      ℕ) : ℤ) ≤ W) ∧
    (((sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length (wm) +
      t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk + t * (sr2lnkreΛ L).G * Kc + t * (sr2lnkreΛ L).G + t +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod : ℕ) : ℤ) ≤ W) ∧
    (((16 * (X + ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod + PA + 2) : ℕ) : ℤ) ≤ W) ∧
    (PA ≤ Sp) ∧
    (X ≤ Sp) ∧
    (((16 * (sr2lnkrtEdStM (t * (sr2lnkreΛ L).G * Kc * 5) (t * (sr2lnkreΛ L).G * Kc * 2) Kc
      (sr2lnkreΛ L).G t (sr2lnkreFA L nc).wl.length (sr2lnkreFF L nc).wl.length (wm)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) t Kc ks).prod X +
      (sr2lnkreHY L nc).length) : ℕ) : ℤ) ≤ W) ∧
    (FR + nB * (nT + nF) ≤ Sp) := by
  subst ht hKc hnT hnF hnB hks hPA hwm
  have A := sr2lnkrfdZ2_at hk hL nc om (η := η) (N := N) (es := es) X
  n2at A
  generalize sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X = Z at *
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  have hnb := hL.nb_pos
  have uV := sr2lnkrfdFV_wl_length (L := L) nc
  have uA := sr2lnkrfdFA_wl_length (L := L) nc
  have uT := sr2lnkrfdFT_wl_length (L := L) nc
  have uF := sr2lnkrfdFF_wl_length (L := L) nc
  have uY := sr2lnkreHY_length' (L := L) nc
  have uWF := sr2lnkreWF_length (L := L) nc
  have uWO := sr2lnkreWO_length (L := L) nc
  have nkV : (sr2lnkreFV L nc).nk = 2 := rfl
  have nkA : (sr2lnkreFA L nc).nk = 5 := rfl
  have e1 : (sr2lnkreΛ L).G = L.nb := rfl
  have e2 : (sr2lnkreΛ L).kOff = sr2lnkrmM L.nb + 32 := rfl
  have hwmG : sr2lnkreWm L nc ≤ sr2lnkrfdWm L nc := by unfold sr2lnkrfdWm; omega
  unfold sr2lnkrfdN2K at hS
  have cast : ∀ x : ℕ, x ≤ 4000 * Z → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hZW
  refine ⟨by omega, by omega, by omega, ?_, by omega, ?_, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
    by omega, by omega, ?_, by omega⟩
  · refine sr2lnkrfd_W5B' (L := L) nc om hwmG hWm0 hTb hSW ?_ ?_ ?_ ?_ hL.nb_pos hWm1 hDmA (by rw [e1, e2]; omega)
    · refine cast _ ?_
      unfold sr2lnkrtEdDwB sr2lnkrexrB
      rw [e1, uV, nkV]; omega
    · refine cast _ ?_
      unfold sr2lnkrtEdDwB sr2lnkrexrB
      rw [e1, uA, nkA]; omega
    · refine cast _ ?_
      rw [e1, uWF]; omega
    · refine cast _ ?_
      rw [e1, uWO]; omega
  · intro i hi
    rw [hdgφ i]
    unfold Sr2lnkdSplit.dig
    split_ifs with h
    · have := (φ ⟨i, h⟩).isLt; omega
    · omega
  · refine cast _ ?_
    unfold sr2lnkrtEdStM sr2lnkrexrB
    rw [e1, uA, uT, uY]; omega
  · refine cast _ ?_
    unfold sr2lnkrtEdStM sr2lnkrexrB
    rw [e1, uA]; omega
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [e1, uV, nkV]; omega
  · refine cast _ ?_
    omega
  · refine cast _ ?_
    unfold sr2lnkrtEdStM sr2lnkrexrB
    rw [e1, uA, uF, uY]; omega

end N2g

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: generic size lemmas (`ModSr2LayNestedKindRamFrDonePkG`)

Prefix `sr2lnkrfd`. `sr2lnkrfd_fam_prod_le`: the product of the radix list of any family `F` is at most
`2^(t * (G * (Kc * F.wl.sum)))`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrfd_sumget_le (l : List ℕ) (M : ℕ) : ∑ i ∈ range M, l.getD i 0 ≤ l.sum := by
  have h : ∀ M, ∑ i ∈ range M, l.getD i 0 = (l.take M).sum := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih, List.take_add_one, List.sum_append]
      cases h : l[M]? with
      | none => simp [List.getD_eq_getElem?_getD, h]
      | some a => simp [List.getD_eq_getElem?_getD, h]
  rw [h]
  conv_rhs => rw [← List.take_append_drop M l]
  rw [List.sum_append]; omega

theorem sr2lnkrfd_wrow_le (F : Sr2lnkrexrF) (g : ℕ) :
    ∑ q ∈ range F.nk, F.w g q ≤ F.wl.sum := by
  have h := sr2lnkrfd_sumget_le F.wl (g * F.nk + F.nk)
  rw [Finset.sum_range_add] at h
  unfold Sr2lnkrexrF.w
  omega

theorem sr2lnkrfd_fam_prod_le (F : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (t Kc : ℕ) (ks : ℕ → ℕ)
    (hks : ∀ g, ks g ≤ Kc) :
    (F.bs Λ t Kc ks).prod ≤ 2 ^ (t * (Λ.G * (Kc * F.wl.sum))) :=
  sr2lnkw_bs_le t Λ.G Kc F.nk ks F.w hks F.wl.sum fun g _ => sr2lnkrfd_wrow_le F g

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: the atom bounds (`ModSr2LayNestedKindRamFrDonePkA`)

Prefix `sr2lnkrfd`. For `N ≥ N0 = 2^(K Bp)`: every instance quantity of the frame writer
(radix products of the families, `PrV κ`, `∏ UL^ks`, `t`, `Kc`, `nTag`, `nFam`, `nBlk`, `numR`,
`numJ`, `nP`, `nPv`, `rad`, `2^wm`, `wm`) is at most `N^Ka` (`sr2lnkrfdPkKa L nc η`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The sum of the width lists of the eight families. -/
noncomputable def sr2lnkrfdPkWs (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  (sr2lnkrfdFO L nc).wl.sum + (sr2lnkreFV L nc).wl.sum + (sr2lnkreFA L nc).wl.sum +
    (sr2lnkrfdFR L nc).wl.sum + (sr2lnkrfdFM L nc).wl.sum + (sr2lnkrfdFJ L nc).wl.sum +
    (sr2lnkreFT L nc).wl.sum + (sr2lnkreFF L nc).wl.sum

/-- The sum of the radix lists. -/
noncomputable def sr2lnkrfdPkUs (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  (sr2lnkrfdUL L nc 0).sum + (sr2lnkrfdUL L nc 1).sum + (sr2lnkrfdUL L nc 2).sum

/-- The capacity exponent per repetition. -/
noncomputable def sr2lnkrfdPkCC (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  L.nb * (L.nb * sr2lnkB L * sr2lnkrfdPkWs L nc) + L.nb * (sr2lnkrfdPkUs L nc * (L.nb * sr2lnkB L)) +
    sr2lnkwC L nc

/-- **The common exponent `Ka`** of the atoms. -/
noncomputable def sr2lnkrfdPkKa (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  2 * sr2lnkvKt L η * sr2lnkrfdPkCC L nc + sr2lnkwK L nc η + 2 * sr2lnkvKt L η +
    L.nb * sr2lnkB L + L.nb + L.nb * (sr2lnkrfdPkUs L nc * (L.nb * sr2lnkB L)) + sr2lnkrfdWm L nc + 2

theorem sr2lnkrfd_pow_le {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right hN h

/-- Product of `UL^ks` is at most `2^(nb (Us B))`. -/
theorem sr2lnkrfd_ULprod_le (u : List ℕ) (nb B : ℕ) (ks : ℕ → ℕ) (hks : ∀ g, ks g ≤ B) :
    ∏ g ∈ range nb, u.getD g 0 ^ ks g ≤ 2 ^ (nb * (u.sum * B)) := by
  have h1 : ∀ g, u.getD g 0 ^ ks g ≤ 2 ^ (u.sum * B) := by
    intro g
    have hg : u.getD g 0 ≤ u.sum := by
      by_cases h : g < u.length
      · have := List.le_sum_of_mem (List.getElem_mem (l := u) (n := g) h)
        simpa [List.getD_eq_getElem?_getD, h] using this
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)]
    calc u.getD g 0 ^ ks g ≤ (2 ^ u.sum) ^ ks g :=
          Nat.pow_le_pow_left ((hg.trans (Nat.lt_two_pow_self).le)) _
      _ ≤ (2 ^ u.sum) ^ B := Nat.pow_le_pow_right (by positivity) (hks g)
      _ = 2 ^ (u.sum * B) := by rw [← pow_mul]
  calc ∏ g ∈ range nb, u.getD g 0 ^ ks g ≤ ∏ _g ∈ range nb, 2 ^ (u.sum * B) :=
        Finset.prod_le_prod' fun g _ => h1 g
    _ = 2 ^ (nb * (u.sum * B)) := by rw [prod_const, card_range, ← pow_mul, Nat.mul_comm]


section Atoms

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The atoms bounded by `N^Ka`. -/
structure Sr2lnkrfdPkAt (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ)
    (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) : Prop where
  fO : ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fR : ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fM : ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fJ : ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fT : ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  fF : ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
    (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ N ^ sr2lnkrfdPkKa L nc η
  q0 : sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0 ≤ N ^ sr2lnkrfdPkKa L nc η
  q1 : sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1 ≤ N ^ sr2lnkrfdPkKa L nc η
  q2 : sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2 ≤ N ^ sr2lnkrfdPkKa L nc η
  u0 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) ≤
    N ^ sr2lnkrfdPkKa L nc η
  u1 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) ≤
    N ^ sr2lnkrfdPkKa L nc η
  u2 : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) ≤
    N ^ sr2lnkrfdPkKa L nc η
  ht : sr2lnksT L nc η N es ≤ N ^ sr2lnkrfdPkKa L nc η
  hKc : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ N ^ sr2lnkrfdPkKa L nc η
  hnT : (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) ≤ N ^ sr2lnkrfdPkKa L nc η
  hnF : (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ N ^ sr2lnkrfdPkKa L nc η
  hnB : (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ N ^ sr2lnkrfdPkKa L nc η
  hrad : sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es ≤
    N ^ sr2lnkrfdPkKa L nc η
  hwm : 2 ^ sr2lnkrfdWm L nc ≤ N ^ sr2lnkrfdPkKa L nc η
  hnb : L.nb ≤ N ^ sr2lnkrfdPkKa L nc η

set_option maxHeartbeats 4000000 in
theorem sr2lnkrfd_pk_at (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S0.dom (es.map (srExchRate N))) : Sr2lnkrfdPkAt hk hL nc om η N es := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hN1 : 1 ≤ N := by omega
  have hdom' : S0.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom'
    have hM := sr2lnkM_pos L
    nlinarith
  have hKcle : (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L :=
    sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hks
  have hksle := (sr2lnkreΓ hk hL nc om η N es).ks_le
  have hKa : sr2lnkrfdPkKa L nc η = 2 * sr2lnkvKt L η * sr2lnkrfdPkCC L nc + sr2lnkwK L nc η +
    2 * sr2lnkvKt L η + L.nb * sr2lnkB L + L.nb + L.nb * (sr2lnkrfdPkUs L nc * (L.nb * sr2lnkB L)) +
    sr2lnkrfdWm L nc + 2 := rfl
  have hCC : sr2lnkrfdPkCC L nc = L.nb * (L.nb * sr2lnkB L * sr2lnkrfdPkWs L nc) +
    L.nb * (sr2lnkrfdPkUs L nc * (L.nb * sr2lnkB L)) + sr2lnkwC L nc := rfl
  have hp : ∀ x, x ≤ sr2lnkrfdPkCC L nc → 2 ^ (sr2lnksT L nc η N es * x) ≤ N ^ sr2lnkrfdPkKa L nc η := by
    intro x hx
    refine (sr2lnkw_two_pow_le hN2 htl x).trans (sr2lnkrfd_pow_le hN1 ?_)
    have : 2 * sr2lnkvKt L η * x ≤ 2 * sr2lnkvKt L η * sr2lnkrfdPkCC L nc := Nat.mul_le_mul_left _ hx
    omega
  have hWs : ∀ F : Sr2lnkrexrF, F.wl.sum ≤ sr2lnkrfdPkWs L nc → ((F.bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod) ≤
      N ^ sr2lnkrfdPkKa L nc η := by
    intro F hF
    refine (sr2lnkrfd_fam_prod_le F (sr2lnkreΛ L) _ _ _ hksle).trans (hp _ ?_)
    have h1 : (sr2lnkreΛ L).G * ((sr2lnkreΓ hk hL nc om η N es).Kc * F.wl.sum) ≤
        L.nb * (L.nb * sr2lnkB L * sr2lnkrfdPkWs L nc) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hKcle hF)
    omega
  have hsum : ∀ κ < 3, (sr2lnkrfdUL L nc κ).sum ≤ sr2lnkrfdPkUs L nc := by
    intro κ hκ; unfold sr2lnkrfdPkUs; interval_cases κ <;> omega
  have hupr : ∀ κ < 3, (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^
      (sr2lnkreΓ hk hL nc om η N es).ks g) ≤
      2 ^ (L.nb * (sr2lnkrfdPkUs L nc * (L.nb * sr2lnkB L))) := by
    intro κ hκ
    refine (sr2lnkrfd_ULprod_le _ L.nb (L.nb * sr2lnkB L) _ (fun g => (hksle g).trans hKcle)).trans ?_
    refine Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hsum κ hκ)))
  have h2N : ∀ x, x ≤ sr2lnkrfdPkKa L nc η → 2 ^ x ≤ N ^ sr2lnkrfdPkKa L nc η := fun x hx =>
    (Nat.pow_le_pow_left hN2 x).trans (sr2lnkrfd_pow_le hN1 hx)
  have hcN : ∀ c, c ≤ sr2lnkrfdPkKa L nc η → c ≤ N ^ sr2lnkrfdPkKa L nc η := fun c hc =>
    (sr2lnkw_const_le hN2 c).trans (sr2lnkrfd_pow_le hN1 hc)
  have hqr : ∀ κ < 3, sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ ≤
      N ^ sr2lnkrfdPkKa L nc η := by
    intro κ hκ
    unfold sr2lnkrfdPrV
    refine le_trans ((Nat.pow_le_pow_left (hupr κ hκ) _).trans (le_of_eq (by rw [← pow_mul, Nat.mul_comm]))) (hp _ ?_)
    omega
  have ht1 : sr2lnksT L nc η N es ≤ N ^ sr2lnkrfdPkKa L nc η := by
    have := (sr2lnkw_two_pow_le hN2 htl 1).trans (sr2lnkrfd_pow_le hN1 (show 2 * sr2lnkvKt L η * 1 ≤ sr2lnkrfdPkKa L nc η by omega))
    have h2 : sr2lnksT L nc η N es < 2 ^ (sr2lnksT L nc η N es * 1) := by
      rw [Nat.mul_one]; exact Nat.lt_two_pow_self
    omega
  have hnTb := sr2lnkw_nTag_le (L := L) (n := sr2lnkpN L nc) (nc := nc) (hcap := sr2lnkp_caps hk hL nc)
    (η := η) (N := N) (es := es) (om := om) hks (sr2lnksT L nc η N es)
  have hnFb := sr2lnkw_nFam_le (L := L) (n := sr2lnkpN L nc) (nc := nc) (hcap := sr2lnkp_caps hk hL nc)
    (η := η) (N := N) (es := es) (om := om) hks (sr2lnksT L nc η N es)
  refine ⟨hWs _ (by unfold sr2lnkrfdPkWs; omega), hWs _ (by unfold sr2lnkrfdPkWs; omega),
    hWs _ (by unfold sr2lnkrfdPkWs; omega), hWs _ (by unfold sr2lnkrfdPkWs; omega),
    hWs _ (by unfold sr2lnkrfdPkWs; omega), hWs _ (by unfold sr2lnkrfdPkWs; omega),
    hWs _ (by unfold sr2lnkrfdPkWs; omega), hWs _ (by unfold sr2lnkrfdPkWs; omega),
    hqr 0 (by norm_num), hqr 1 (by norm_num), hqr 2 (by norm_num),
    (hupr 0 (by norm_num)).trans (h2N _ (by omega)), (hupr 1 (by norm_num)).trans (h2N _ (by omega)),
    (hupr 2 (by norm_num)).trans (h2N _ (by omega)), ht1,
    hKcle.trans (hcN _ (by omega)), hnTb.trans (hp _ (by omega)), hnFb.trans (hp _ (by omega)), ?_, ?_,
    h2N _ (by omega), hcN _ (by omega)⟩
  · show (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nBlk
      (sr2lnksT L nc η N es) ≤ _
    unfold Sr2lnkdSplit.nBlk
    rw [sr2lnks_G]
    have ht2 : sr2lnksT L nc η N es ≤ N ^ (2 * sr2lnkvKt L η) := by
      have h1 := sr2lnkw_two_pow_le hN2 htl 1
      have h2 : sr2lnksT L nc η N es < 2 ^ (sr2lnksT L nc η N es * 1) := by
        rw [Nat.mul_one]; exact Nat.lt_two_pow_self
      calc sr2lnksT L nc η N es ≤ 2 ^ (sr2lnksT L nc η N es * 1) := h2.le
        _ ≤ N ^ (2 * sr2lnkvKt L η * 1) := h1
        _ = _ := by rw [Nat.mul_one]
    calc sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc ≤
          N ^ (2 * sr2lnkvKt L η) * N ^ L.nb * N ^ (L.nb * sr2lnkB L) :=
          Nat.mul_le_mul (Nat.mul_le_mul ht2 (sr2lnkw_const_le hN2 _))
            (hKcle.trans (sr2lnkw_const_le hN2 _))
      _ ≤ N ^ sr2lnkrfdPkKa L nc η := by
          rw [← pow_add, ← pow_add]; exact sr2lnkrfd_pow_le hN1 (by omega)
  · rw [sr2lnkw_rad_eq]
    have : sr2lnkwRad L nc ≤ sr2lnkwK L nc η := by unfold sr2lnkwK; omega
    exact (sr2lnkw_const_le hN2 _).trans (sr2lnkrfd_pow_le hN1 (by omega))

end Atoms

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: the size facts (`ModSr2LayNestedKindRamFrDonePkSz`)

Prefix `sr2lnkrfd`. `X := sr2lnkrfdPkX L nc η N = (N^Ka)^8` (a function of `(N, η)` only). For `N ≥ 2^(K Bp)` and
`Sr2lcPre`, `sr2lnkrfd_pk_sz` proves every size fact the numeric bundles N1/N2 ask for.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The time parameter `X`** of the numeric bundles. -/
noncomputable def sr2lnkrfdPkX (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  (N ^ sr2lnkrfdPkKa L nc η) ^ 8

theorem sr2lnkrfd_pk_mul {M x y a b : ℕ} (hx : x ≤ M ^ a) (hy : y ≤ M ^ b) : x * y ≤ M ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy


theorem sr2lnkrfd_pk_one {M x : ℕ} (hx : x ≤ M) : x ≤ M ^ 1 := by simpa using hx

theorem sr2lnkrfd_pk_succ {M x a : ℕ} (hM : 2 ≤ M) (hx : x ≤ M ^ a) : x + 1 ≤ M ^ (a + 1) := by
  have h1 : 1 ≤ M ^ a := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  nlinarith

/-- The output shape `PO (numR/PV + 1)(nPv/PA + 1)`. -/
theorem sr2lnkrfd_pk_out {M PO PV PA numR nPv : ℕ} (hM : 2 ≤ M) (hPO : PO ≤ M) (hR : numR ≤ M)
    (hP : nPv ≤ M) : PO * ((numR / PV + 1) * (nPv / PA + 1)) ≤ M ^ 5 := by
  have h1 : numR / PV + 1 ≤ M ^ 2 := by
    have := sr2lnkrfd_pk_succ hM (sr2lnkrfd_pk_one (Nat.div_le_self numR PV |>.trans hR))
    simpa using this
  have h2 : nPv / PA + 1 ≤ M ^ 2 := by
    have := sr2lnkrfd_pk_succ hM (sr2lnkrfd_pk_one (Nat.div_le_self nPv PA |>.trans hP))
    simpa using this
  exact sr2lnkrfd_pk_mul (sr2lnkrfd_pk_one hPO) (sr2lnkrfd_pk_mul h1 h2)

/-- The middle shape `PM (numJ / nP / PJ + 1)` for `numJ ≤ M^2`. -/
theorem sr2lnkrfd_pk_mid {M PM PJ numJ nP : ℕ} (hM : 2 ≤ M) (hPM : PM ≤ M) (hJ : numJ ≤ M ^ 2) :
    PM * (numJ / nP / PJ + 1) ≤ M ^ 4 := by
  have h1 : numJ / nP / PJ + 1 ≤ M ^ 3 :=
    sr2lnkrfd_pk_succ hM ((Nat.div_le_self _ PJ).trans ((Nat.div_le_self numJ nP).trans hJ))
  exact sr2lnkrfd_pk_mul (sr2lnkrfd_pk_one hPM) h1

/-- The bound on `Zb`. -/
noncomputable def sr2lnkrfdPkZB (L : Sr2LaySpec) (nc : ℕ) (X : ℕ) : ℕ :=
  (sr2lnkrfdNmCst L nc + 2 * L.nb + 30) * (X * X)

theorem sr2lnkrfd_pk_Zle {t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm cst nb : ℕ}
    (hX : 1 ≤ X) (ht : t ≤ X) (hKc : Kc ≤ X) (hnT : nT ≤ X) (hnF : nF ≤ X) (hnB : nB ≤ X)
    (hPA : PA ≤ X) (hpO : pO ≤ X) (hpV : pV ≤ X) (hpA : pA ≤ X) (hpR : pR ≤ X) (hpM : pM ≤ X)
    (hpJ : pJ ≤ X) (hq0 : q0 ≤ X) (hq1 : q1 ≤ X) (hq2 : q2 ≤ X) (hu0 : u0 ≤ X) (hu1 : u1 ≤ X)
    (hu2 : u2 ≤ X) (hw : 2 ^ wm ≤ X) (hwm : wm ≤ X) :
    sr2lnkrfdNmZ t Kc nT nF nB PA pO pV pA pR pM pJ q0 q1 q2 u0 u1 u2 X wm cst nb ≤
      (cst + 2 * nb + 30) * (X * X) := by
  unfold sr2lnkrfdNmZ
  have hXY : X ≤ X * X := Nat.le_mul_of_pos_left X hX
  have h1 : t * nb ≤ nb * (X * X) := by
    calc t * nb ≤ X * nb := Nat.mul_le_mul_right _ ht
      _ = nb * X := Nat.mul_comm _ _
      _ ≤ nb * (X * X) := Nat.mul_le_mul_left _ hXY
  have h2 : t * nb * Kc ≤ nb * (X * X) := by
    calc t * nb * Kc ≤ (X * nb) * X := Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hKc
      _ = nb * (X * X) := by ring
  have h3 : cst ≤ cst * (X * X) := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : 1 ≤ X * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : (cst + 2 * nb + 30) * (X * X) = cst * (X * X) + 2 * (nb * (X * X)) + 30 * (X * X) := by ring
  rw [e]
  have h2w : 0 < 2 ^ wm := by positivity
  linarith

section PkSz

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- **The size facts** of the frame writer, all `≤ X = sr2lnkrfdPkX L nc η N`. -/
structure Sr2lnkrfdPkSz (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ)
    (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (numR numJ nP nPv : ℕ) : Prop where
  hR : numR ≤ (sr2lnkrfdPkX L nc η N)
  hJ : numJ ≤ (sr2lnkrfdPkX L nc η N)
  hP : nP ≤ (sr2lnkrfdPkX L nc η N)
  hPv : nPv ≤ (sr2lnkrfdPkX L nc η N)
  hPA : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ (sr2lnkrfdPkX L nc η N)
  hpA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (sr2lnkrfdPkX L nc η N)
  hRow : (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) * (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ (sr2lnksT L nc η N es) ≤ (sr2lnkrfdPkX L nc η N)
  hMid : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) * (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) ≤ (sr2lnkrfdPkX L nc η N)
  hMidB : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) * (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) * (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ (sr2lnksT L nc η N es) ≤ (sr2lnkrfdPkX L nc η N)
  hOut : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) * ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) * (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) ≤ (sr2lnkrfdPkX L nc η N)
  hBin : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) * ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) * (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) * (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ (sr2lnksT L nc η N es) ≤ (sr2lnkrfdPkX L nc η N)
  hwm : 2 ^ sr2lnkrfdWm L nc ≤ (sr2lnkrfdPkX L nc η N)
  hXA : 2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (sr2lnkrfdPkX L nc η N)
  hXT : ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (sr2lnkrfdPkX L nc η N)
  hXF : ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ (sr2lnkrfdPkX L nc η N)
  hrad : sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es ≤ (sr2lnkrfdPkX L nc η N)
  hB2 : ∀ ieV OUT, sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 ≤ (sr2lnkrfdPkX L nc η N)
  hB3 : ∀ ieV OUT, sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 3 ≤ (sr2lnkrfdPkX L nc η N)
  hB4 : ∀ ieV OUT, sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 4 ≤ (sr2lnkrfdPkX L nc η N)
  hZ : sr2lnkrfdNmZo hk hL nc om η N es (sr2lnkrfdPkX L nc η N) ≤ sr2lnkrfdPkZB L nc (sr2lnkrfdPkX L nc η N)

theorem sr2lnkrfd_pk_prod_eq (κ : ℕ) (hκ : κ < 3) :
    (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g) =
      ((sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) κ).prod) := by
  rw [← sr2lnkrfd_bs_prod (hcap := sr2lnkp_caps hk hL nc) (om := om) (η := η) (N := N) (es := es) hκ]

theorem sr2lnkrfd_pk_prA :
    (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es =
      sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0 := by
  unfold sr2lnkrfdPrV
  rw [sr2lnkrfd_pk_prod_eq hk hL nc om 0 (by norm_num)]; simp [sr2lnkrfdBs]

theorem sr2lnkrfd_pk_prC :
    (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es =
      sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1 := by
  unfold sr2lnkrfdPrV
  rw [sr2lnkrfd_pk_prod_eq hk hL nc om 1 (by norm_num)]; simp [sr2lnkrfdBs]

theorem sr2lnkrfd_pk_prB :
    (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es =
      sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2 := by
  unfold sr2lnkrfdPrV
  rw [sr2lnkrfd_pk_prod_eq hk hL nc om 2 (by norm_num)]; simp [sr2lnkrfdBs]

set_option maxHeartbeats 16000000 in
theorem sr2lnkrfd_pk_sz {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S0 η N es inst μ csr lim π POOL SLOTS BASE) {nPv : ℕ}
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) :
    Sr2lnkrfdPkSz hk hL nc om η N es numR numJ nP nPv := by
  have hdom : S0.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hAt := sr2lnkrfd_pk_at hk hL nc om hnc hη hN hpre.dom
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hKa2 : 2 ≤ sr2lnkrfdPkKa L nc η := by unfold sr2lnkrfdPkKa; omega
  have hM2 : 2 ≤ N ^ sr2lnkrfdPkKa L nc η :=
    hN2.trans (Nat.le_self_pow (by omega) N)
  set M := N ^ sr2lnkrfdPkKa L nc η with hM
  have hX : ∀ j, j ≤ 8 → M ^ j ≤ sr2lnkrfdPkX L nc η N := fun j hj =>
    Nat.pow_le_pow_right (by omega) hj
  have hX1 : M ≤ sr2lnkrfdPkX L nc η N := by simpa using hX 1 (by norm_num)
  have eO := sr2lnkrfd_hv_prod_PO hk hL nc om (η := η) (N := N) (es := es)
  have eV := sr2lnkrfd_hv_prod_PV hk hL nc om (η := η) (N := N) (es := es)
  have eA := sr2lnkrfd_hv_prod_PA hk hL nc om (η := η) (N := N) (es := es)
  have eR := sr2lnkrfd_hv_prod_PR hk hL nc om (η := η) (N := N) (es := es)
  have eM := sr2lnkrfd_hv_prod_PM hk hL nc om (η := η) (N := N) (es := es)
  have eJ := sr2lnkrfd_hv_prod_PJ hk hL nc om (η := η) (N := N) (es := es)
  have pO : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) ≤ M := eO ▸ hAt.fO
  have pV : (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) ≤ M := eV ▸ hAt.fV
  have pA : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ M := eA ▸ hAt.fA
  have pR : (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) ≤ M := eR ▸ hAt.fR
  have pM : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) ≤ M := eM ▸ hAt.fM
  have pJ : (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) ≤ M := eJ ▸ hAt.fJ
  have hRlt := sr2lnks_numR_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om hpre.size.1
  have hPlt := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
  have hSlt := sr2lnks_slots_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om
    hpre.pool.2.2.2.2.2.2.2
  have hR : numR ≤ M := hRlt.le.trans pV
  have hP : nP ≤ M := hPlt.le.trans pA
  have hPv : nPv ≤ M := by rw [hnPv]; exact max_le hP pA
  have hJ2 : numJ ≤ M ^ 2 := by
    have h1 : numJ ≤ nP * SLOTS := hpre.pool.2.2.1
    have h2 : SLOTS ≤ M := hSlt.le.trans pJ
    calc numJ ≤ nP * SLOTS := h1
      _ ≤ M ^ (1 + 1) := sr2lnkrfd_pk_mul (sr2lnkrfd_pk_one hP) (sr2lnkrfd_pk_one h2)
  have hMid := sr2lnkrfd_pk_mid (nP := nP) (PJ := (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es))
    hM2 pM hJ2
  have hq0 := hAt.q0
  have hq1 := hAt.q1
  have hq2 := hAt.q2
  have hOut := sr2lnkrfd_pk_out (PV := (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    (PA := (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)) hM2 pO hR hPv
  have hRow : (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) *
      (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ M ^ 2 := by
    rw [sr2lnkrfd_pk_prC hk hL nc om]
    exact sr2lnkrfd_pk_mul (sr2lnkrfd_pk_one pR) (sr2lnkrfd_pk_one hq1)
  have hMidB : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
      (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) *
      (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ M ^ 5 := by
    rw [sr2lnkrfd_pk_prB hk hL nc om]
    exact sr2lnkrfd_pk_mul hMid (sr2lnkrfd_pk_one hq2)
  have hBin : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
      ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) *
      (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ M ^ 6 := by
    rw [sr2lnkrfd_pk_prA hk hL nc om]
    exact sr2lnkrfd_pk_mul hOut (sr2lnkrfd_pk_one hq0)
  have hw := hAt.hwm
  have hpA := hAt.fA
  refine ⟨hR.trans hX1, hJ2.trans (hX 2 (by norm_num)), hP.trans hX1, hPv.trans hX1, pA.trans hX1,
    hpA.trans hX1, hRow.trans (hX 2 (by norm_num)),
    hMid.trans (hX 4 (by norm_num)), hMidB.trans (hX 5 (by norm_num)), hOut.trans (hX 5 (by norm_num)),
    hBin.trans (hX 6 (by norm_num)), hw.trans hX1, ?_,
    hAt.fT.trans hX1, hAt.fF.trans hX1, hAt.hrad.trans hX1, ?_, ?_, ?_, ?_⟩
  · exact (sr2lnkrfd_pk_mul (sr2lnkrfd_pk_one hw) (sr2lnkrfd_pk_one hpA)).trans (hX _ (by norm_num))
  · intro ieV OUT
    have e : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 =
        (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
        ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
          (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) *
        (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es := by
      rw [sr2lnkrfd_pk_prA hk hL nc om]
      simp only [sr2lnkrfdHvI, sr2lnkrfdHv, eO, eV, eA]
    rw [e]; exact hBin.trans (hX 6 (by norm_num))
  · intro ieV OUT
    have e : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 3 =
        (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) *
        (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es := by
      rw [sr2lnkrfd_pk_prC hk hL nc om]
      simp only [sr2lnkrfdHvI, sr2lnkrfdHv, eR]
    rw [e]; exact hRow.trans (hX 2 (by norm_num))
  · intro ieV OUT
    have e : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 4 =
        (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
        (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) *
        (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es := by
      rw [sr2lnkrfd_pk_prB hk hL nc om]
      simp only [sr2lnkrfdHvI, sr2lnkrfdHv, eM, eJ]
    rw [e]; exact hMidB.trans (hX 5 (by norm_num))
  · have hX0 : 1 ≤ sr2lnkrfdPkX L nc η N := (by omega : 1 ≤ M).trans hX1
    have hwm : sr2lnkrfdWm L nc ≤ 2 ^ sr2lnkrfdWm L nc := Nat.lt_two_pow_self.le
    have h2 := hAt.hwm.trans hX1
    unfold sr2lnkrfdNmZo
    exact sr2lnkrfd_pk_Zle hX0 (hAt.ht.trans hX1) (hAt.hKc.trans hX1) (hAt.hnT.trans hX1)
      (hAt.hnF.trans hX1) (hAt.hnB.trans hX1) (pA.trans hX1) (hAt.fO.trans hX1)
      (hAt.fV.trans hX1) (hAt.fA.trans hX1) (hAt.fR.trans hX1) (hAt.fM.trans hX1) (hAt.fJ.trans hX1)
      (hAt.q0.trans hX1) (hAt.q1.trans hX1) (hAt.q2.trans hX1) (hAt.u0.trans hX1) (hAt.u1.trans hX1)
      (hAt.u2.trans hX1) h2 (hwm.trans h2)

end PkSz

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Nested kind RAM pe: N-independence of the program constants (`ModSr2LayNestedKindRamPeCg`)

Prefix `sr2lnkrpd2`. The expression tables `sr2lnkreceOinL`, `sr2lnkreceOoutL`, `sr2lnkreqbPcL`,
`sr2lnkreqbFbL`, `sr2lnkreqbQtL` and the cell table `sr2lnkrtbList` mention the geometry `Γ` and
the split `Y` of an instance `(η, N, es)`, but read only fields that depend on `(L, nc, om)`.
Each is equal at any two instances (`rfl` after unfolding; the group count is `L.nb` by
`sr2lnks_G`; rewriting `sr2lnklG ent` gives kernel timeouts, so `generalize` it away).
-/

namespace APSPResearch.Modular.SharedRows

section Cg

variable (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
  (η η' : ℚ) (N N' : ℕ) (es es' : List ℕ)

theorem sr2lnkrpd2_G : sr2lnklG (sr2lnksEnt L n nc η N es) = sr2lnklG (sr2lnksEnt L n nc η' N' es') :=
  (sr2lnks_G L n nc η N es).trans (sr2lnks_G L n nc η' N' es').symm

theorem sr2lnkrpd2_Oin (g a b : ℕ) :
    sr2lnkrcoOin (Γ := sr2lnksGeo L n nc hcap η N es om) g a b =
    sr2lnkrcoOin (Γ := sr2lnksGeo L n nc hcap η' N' es' om) g a b := by
  unfold sr2lnkrcoOin
  rfl

/-- The envelope of a family, as a function of the geometry fields only. -/
def sr2lnkrpd2Env (oT oS : ℕ → ℕ) (dense : ℕ → Bool)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (oT g + oS g))) (yi oi : ℕ → ℕ) (g F : ℕ) :
    Finset (Fin (oT g + oS g)) :=
  ((Finset.range (2 ^ yi g)).biUnion fun j =>
      sr2lnkbrTf (m := oT g) (if dense g then 1 else om g (F * 2 ^ yi g + j))) ∪
    sr2lnkbrTf (m := oT g + oi g) (if dense g then 1 else om g (F * 2 ^ yi g))

def sr2lnkrpd2Oout (oT oS : ℕ → ℕ) (dense : ℕ → Bool)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (oT g + oS g))) (yi oi : ℕ → ℕ) (g a F : ℕ) : ℕ :=
  ((sr2lnkbrTf (m := oT g) (if dense g then 1 else om g a)) \ (sr2lnkrpd2Env oT oS dense om yi oi g F)).card

def sr2lnkrpd2Qt (oT oS : ℕ → ℕ) (dense : ℕ → Bool)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (oT g + oS g))) (yi oi : ℕ → ℕ) (g F : ℕ) : ℕ :=
  (sr2lnkrpd2Env oT oS dense om yi oi g F).card


theorem sr2lnkrpd2_Qt_gen {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (g F : ℕ) : sr2lnkreoQt Y g F = sr2lnkrpd2Qt Γ.oT Γ.oS Γ.dense Γ.om Y.yi Y.oi g F := rfl

theorem sr2lnkrpd2_Oout (g a F : ℕ) :
    sr2lnkreoOout (sr2lnkdSplitOf L n nc hcap η N es om) g a F =
    sr2lnkreoOout (sr2lnkdSplitOf L n nc hcap η' N' es' om) g a F := by
  have h : ∀ (η : ℚ) (N : ℕ) (es : List ℕ),
      sr2lnkreoOout (sr2lnkdSplitOf L n nc hcap η N es om) g a F =
      sr2lnkrpd2Oout (sr2lnksOT L nc) (sr2lnksOS L nc) (sr2lnklmDense (sr2lnkTy L n)) om
        (fun g => (sr2lnksPos L nc g).yi) (fun g => (sr2lnksPos L nc g).oi) g a F :=
    fun _ _ _ => rfl
  rw [h η N es, h η' N' es']

theorem sr2lnkrpd2_Qt (g F : ℕ) :
    sr2lnkreoQt (sr2lnkdSplitOf L n nc hcap η N es om) g F =
    sr2lnkreoQt (sr2lnkdSplitOf L n nc hcap η' N' es' om) g F := by
  have h : ∀ (η : ℚ) (N : ℕ) (es : List ℕ),
      sr2lnkreoQt (sr2lnkdSplitOf L n nc hcap η N es om) g F =
      sr2lnkrpd2Qt (sr2lnksOT L nc) (sr2lnksOS L nc) (sr2lnklmDense (sr2lnkTy L n)) om
        (fun g => (sr2lnksPos L nc g).yi) (fun g => (sr2lnksPos L nc g).oi) g F :=
    fun _ _ _ => rfl
  rw [h η N es, h η' N' es']

theorem sr2lnkrpd2_OinL (CH : ℕ) :
    sr2lnkreceOinL (Γ := sr2lnksGeo L n nc hcap η N es om) CH =
    sr2lnkreceOinL (Γ := sr2lnksGeo L n nc hcap η' N' es' om) CH := by
  unfold sr2lnkreceOinL
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  exact congrArg (sr2lnkreceT3 G CH CH) (funext fun g => funext fun a => funext fun b =>
    sr2lnkrpd2_Oin L n nc hcap om η η' N N' es es' g a b)

theorem sr2lnkrpd2_OoutL (CH CF : ℕ) :
    sr2lnkreceOoutL (sr2lnkdSplitOf L n nc hcap η N es om) CH CF =
    sr2lnkreceOoutL (sr2lnkdSplitOf L n nc hcap η' N' es' om) CH CF := by
  unfold sr2lnkreceOoutL
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  exact congrArg (sr2lnkreceT3 G CH CF) (funext fun g => funext fun a => funext fun F =>
    sr2lnkrpd2_Oout L n nc hcap om η η' N N' es es' g a F)

theorem sr2lnkrpd2_QtL (CF : ℕ) :
    sr2lnkreqbQtL (sr2lnkdSplitOf L n nc hcap η N es om) CF =
    sr2lnkreqbQtL (sr2lnkdSplitOf L n nc hcap η' N' es' om) CF := by
  unfold sr2lnkreqbQtL
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  exact congrArg (sr2lnkreceT3 G 1 CF) (funext fun g => funext fun a => funext fun F =>
    sr2lnkrpd2_Qt L n nc hcap om η η' N N' es es' g F)

theorem sr2lnkrpd2_PcL :
    sr2lnkreqbPcL (Γ := sr2lnksGeo L n nc hcap η N es om) =
    sr2lnkreqbPcL (Γ := sr2lnksGeo L n nc hcap η' N' es' om) := by
  unfold sr2lnkreqbPcL
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  rfl

theorem sr2lnkrpd2_FbL :
    sr2lnkreqbFbL (sr2lnkdSplitOf L n nc hcap η N es om) =
    sr2lnkreqbFbL (sr2lnkdSplitOf L n nc hcap η' N' es' om) := by
  unfold sr2lnkreqbFbL
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  rfl

theorem sr2lnkrpd2_tbList (np K OB rad E : ℕ) :
    sr2lnkrtbList (sr2lnkdSplitOf L n nc hcap η N es om) L np K
        (sr2lnklG (sr2lnksEnt L n nc η N es)) OB rad E =
    sr2lnkrtbList (sr2lnkdSplitOf L n nc hcap η' N' es' om) L np K
        (sr2lnklG (sr2lnksEnt L n nc η' N' es')) OB rad E := by
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  generalize sr2lnklG (sr2lnksEnt L n nc η N es) = G at hG ⊢
  generalize sr2lnklG (sr2lnksEnt L n nc η' N' es') = G' at hG ⊢
  subst hG
  unfold sr2lnkrtbList
  refine congrArg (List.map · (List.range (sr2lnkrtbRs np K G OB rad).prod)) (funext fun i => ?_)
  unfold sr2lnkrtbTab sr2lnkrtbF
  rfl

end Cg

/-- **The pe expression is independent of the instance** `(η, N, es)`. -/
theorem sr2lnkrpd2_E (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
  (η η' : ℚ) (N N' : ℕ) (es es' : List ℕ) (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (V : Sr2lnkreceLv) (G : Sr2lnkreaiL)
    (CH CF np K OB rad : ℕ) (T : List ℕ) (pOut XO M ℓ : ℕ) :
    sr2lnkrpdE (sr2lnkdSplitOf L n nc hcap η N es om) FT FF FI FA Λ V G CH CF np K OB rad T pOut XO M ℓ =
    sr2lnkrpdE (sr2lnkdSplitOf L n nc hcap η' N' es' om) FT FF FI FA Λ V G CH CF np K OB rad T pOut XO M ℓ := by
  have hG := sr2lnkrpd2_G L n nc η η' N N' es es'
  unfold sr2lnkrpdE sr2lnkrtpE sr2lnkreprAE sr2lnkreprBE sr2lnkreprAa sr2lnkreaaE sr2lnkreaoE
    sr2lnkreaoE3 sr2lnkreaoE2 sr2lnkreaoE1 sr2lnkreaiE sr2lnkreaiE3 sr2lnkreaiE2 sr2lnkreaiE1
    sr2lnkreqbQE sr2lnkreqbPcE
  simp only [hG, sr2lnkrpd2_OinL L n nc hcap om η η' N N' es es', sr2lnkrpd2_OoutL L n nc hcap om η η' N N' es es',
    sr2lnkrpd2_QtL L n nc hcap om η η' N N' es es', sr2lnkrpd2_PcL L n nc hcap om η η' N N' es es',
    sr2lnkrpd2_FbL L n nc hcap om η η' N N' es es']

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Nested kind RAM pe: the program constants (`ModSr2LayNestedKindRamPeCs`)

Prefix `sr2lnkrpd2`. The constants `OB, CH, CF, Bq` of the pe expression, as functions of
`(L, nc)` only (they are sums over the `L.nb` groups), with the size hypotheses of
`sr2lnkrpd_glob` at every instance.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cs

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The omitted-target bound. -/
def sr2lnkrpd2OB (L : Sr2LaySpec) (nc : ℕ) : ℕ := ∑ g ∈ range L.nb, sr2lnksOT L nc g

/-- The chunk-radix bound `Σ_g 2^{ch_g}`. -/
def sr2lnkrpd2CH (L : Sr2LaySpec) (nc : ℕ) : ℕ := ∑ g ∈ range L.nb, 2 ^ sr2lnksCH L nc g

/-- The block width bound. -/
def sr2lnkrpd2Bq (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ∑ g ∈ range L.nb, (sr2lnksFT L nc g + (sr2lnksPos L nc g).b + (sr2lnksOT L nc g + sr2lnksOS L nc g))

theorem sr2lnkrpd2_hOB : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
    (sr2lnkreΓ hk hL nc om η N es).oT g ≤ sr2lnkrpd2OB L nc := fun g hg => by
  rw [sr2lnks_G] at hg
  exact single_le_sum (f := fun g => sr2lnksOT L nc g) (fun _ _ => Nat.zero_le _) (mem_range.2 hg)

theorem sr2lnkrpd2_hCH : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
    2 ^ (sr2lnkreΓ hk hL nc om η N es).ch g ≤ sr2lnkrpd2CH L nc := fun g hg => by
  rw [sr2lnks_G] at hg
  exact single_le_sum (f := fun g => 2 ^ sr2lnksCH L nc g) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hg)

theorem sr2lnkrpd2_hBq : ∀ g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es),
    (sr2lnkreΓ hk hL nc om η N es).fT g + (sr2lnkreZ hk hL nc om η N es).bW g +
      ((sr2lnkreΓ hk hL nc om η N es).oT g + (sr2lnkreΓ hk hL nc om η N es).oS g) ≤
        sr2lnkrpd2Bq L nc := fun g hg => by
  rw [sr2lnks_G] at hg
  exact single_le_sum (f := fun g => sr2lnksFT L nc g + (sr2lnksPos L nc g).b +
    (sr2lnksOT L nc g + sr2lnksOS L nc g)) (fun _ _ => Nat.zero_le _) (mem_range.2 hg)


/-- **The exponent cap of the cell table** (a program constant): `Σ_{g,p,α} ⌈|u|⌉ (fT g + oT g)`. -/
noncomputable def sr2lnkrpd2Etab (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ∑ g ∈ range L.nb, ∑ p ∈ range L.np, ∑ α ∈ range (sr2lnkesK L),
    ⌈|sr2lnkprU L p α g|⌉₊ * (sr2lnksFT L nc g + sr2lnksOT L nc g)

/-- **The exponent cap holds at every pair and block of every instance.** -/
theorem sr2lnkrpd2_EAll : ∀ i < L.np * sr2lnkesK L,
    Sr2lnkrctEAll (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) L (sr2lnkrpd2Etab L nc)
      (i / sr2lnkesK L) (i % sr2lnkesK L) := fun i hi => by
  have hK : 0 < sr2lnkesK L := by
    rcases Nat.eq_zero_or_pos (sr2lnkesK L) with h | h
    · rw [h] at hi; simp at hi
    · exact h
  have hp : i / sr2lnkesK L < L.np := by rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hα : i % sr2lnkesK L < sr2lnkesK L := Nat.mod_lt _ hK
  intro k _ β hβ
  refine sr2lnkrct_eok _ _ L _ _ _ k hβ ?_
  obtain ⟨-, hg, -⟩ := (sr2lnkec_mem_blocks (sr2lnkreΓ hk hL nc om η N es)).1 hβ
  rw [sr2lnks_G] at hg
  have h3 : ⌈|sr2lnkprU L (i / sr2lnkesK L) (i % sr2lnkesK L) β.2.1|⌉₊ *
      (sr2lnksFT L nc β.2.1 + sr2lnksOT L nc β.2.1) ≤ sr2lnkrpd2Etab L nc := by
    unfold sr2lnkrpd2Etab
    refine le_trans ?_ (single_le_sum (f := fun g => ∑ p ∈ range L.np, ∑ α ∈ range (sr2lnkesK L),
      ⌈|sr2lnkprU L p α g|⌉₊ * (sr2lnksFT L nc g + sr2lnksOT L nc g))
      (fun _ _ => Nat.zero_le _) (mem_range.2 hg))
    refine le_trans ?_ (single_le_sum (f := fun p => ∑ α ∈ range (sr2lnkesK L),
      ⌈|sr2lnkprU L p α β.2.1|⌉₊ * (sr2lnksFT L nc β.2.1 + sr2lnksOT L nc β.2.1))
      (fun _ _ => Nat.zero_le _) (mem_range.2 hp))
    exact single_le_sum (f := fun α => ⌈|sr2lnkprU L (i / sr2lnkesK L) α β.2.1|⌉₊ *
      (sr2lnksFT L nc β.2.1 + sr2lnksOT L nc β.2.1)) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hα)
  exact h3


/-- The weight-exponent coefficient bound `Σ_{p,k,j} ⌈|C|⌉`. -/
noncomputable def sr2lnkrpd2Ew (L : Sr2LaySpec) : ℕ :=
  ∑ p ∈ range L.np, ∑ k ∈ range 3, ∑ j : Fin L.nb, ⌈|sr2lnkrewxC L p k j|⌉₊

theorem sr2lnkrpd2_xabs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {p k : ℕ} (hp : p < L.np) (hk : k < 3) :
    |sr2lnkrewxX S L N es p k| ≤ (sr2lnkrpd2Ew L : ℚ) := by
  rw [sr2lnkrewx_X hL hdom]
  set lam := L.lam (es.map (srExchRate N))
  have h0 : ∀ j, 0 ≤ lam j := fun j => hL.lam_nonneg _ hdom j
  have h1 : ∀ j, lam j ≤ 1 := fun j => by
    rw [← hL.lam_sum _ hdom]
    exact single_le_sum (f := lam) (fun i _ => h0 i) (mem_univ j)
  have hsum : |∑ j, sr2lnkrewxC L p k j * lam j| ≤ ∑ j, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (h0 j)]
    have := Nat.le_ceil |sr2lnkrewxC L p k j|
    calc _ ≤ |sr2lnkrewxC L p k j| * 1 := mul_le_mul_of_nonneg_left (h1 j) (abs_nonneg _)
      _ ≤ _ := by linarith
  refine hsum.trans ?_
  unfold sr2lnkrpd2Ew
  push_cast
  refine le_trans ?_ (le_of_eq rfl)
  have e1 : ∑ j : Fin L.nb, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ) ≤
      ∑ k ∈ range 3, ∑ j : Fin L.nb, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ) :=
    single_le_sum (f := fun k => ∑ j : Fin L.nb, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ))
      (fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (mem_range.2 hk)
  have e2 : ∑ k ∈ range 3, ∑ j : Fin L.nb, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ) ≤
      ∑ p ∈ range L.np, ∑ k ∈ range 3, ∑ j : Fin L.nb, ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ) :=
    single_le_sum (f := fun p => ∑ k ∈ range 3, ∑ j : Fin L.nb,
      ((⌈|sr2lnkrewxC L p k j|⌉₊ : ℕ) : ℚ)) (fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => Nat.cast_nonneg _) (mem_range.2 hp)
  exact_mod_cast e1.trans e2

/-- **The weight exponents are `≤ Ew (log₂ N + 1)`.** -/
theorem sr2lnkrpd2_hE {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    ∀ p < L.np, ∀ i < 6, sr2lnkrewxE S L N es p i ≤ sr2lnkrpd2Ew L * (Nat.log2 N + 1) := by
  intro p hp i hi
  have hl0 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
  unfold sr2lnkrewxE
  split_ifs with h3
  · have hx := sr2lnkrpd2_xabs hL hdom hp h3
    refine Nat.ceil_le.2 ?_
    push_cast
    calc _ ≤ |sr2lnkrewxX S L N es p i| * ((Nat.log2 N : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hx (by linarith)
  · have hx := sr2lnkrpd2_xabs hL hdom hp (show i - 3 < 3 by omega)
    refine Nat.floor_le_of_le ?_
    push_cast
    have h1 : -sr2lnkrewxX S L N es p (i - 3) * (Nat.log2 N : ℚ) ≤
        |sr2lnkrewxX S L N es p (i - 3)| * (Nat.log2 N : ℚ) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) hl0
    have h2 : |sr2lnkrewxX S L N es p (i - 3)| * (Nat.log2 N : ℚ) ≤
        (sr2lnkrpd2Ew L : ℚ) * (Nat.log2 N : ℚ) := mul_le_mul_of_nonneg_right hx hl0
    nlinarith [Nat.cast_nonneg (α := ℚ) (sr2lnkrpd2Ew L)]


/-- The size constant `X = N^{2 Kt C}` bounding `nFam`, `nI`, the pool indices. -/
noncomputable def sr2lnkrpd2X (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  N ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc)

section Sz

variable (hnc : 0 < nc) {η} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
  {es : List ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)

include hk hL om hnc hη hN hpre

theorem sr2lnkrpd2_nTag_le_X :
    (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  exact (sr2lnkw_nTag_le hks _).trans
    (sr2lnkw_two_pow_le hN2 htl _)

theorem sr2lnkrpd2_hFX :
    (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have h := sr2lnkrpd2_nTag_le_X hk hL nc om hnc hη hN hpre
  have hZ : ∀ g, (sr2lnkreZ hk hL nc om η N es).hi g ≤ (sr2lnkreΓ hk hL nc om η N es).tg g ∧
      (sr2lnkreZ hk hL nc om η N es).yi g ≤ (sr2lnkreΓ hk hL nc om η N es).ch g :=
    fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g
  have e := sr2lnkrpd_nTag_eq (sr2lnkreZ hk hL nc om η N es) hZ (sr2lnksT L nc η N es)
  have hpos : 0 < sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) := by
    have := sr2lnkw_nTag_eq L _ nc (sr2lnkp_caps hk hL nc) η N es om (sr2lnksT L nc η N es)
    have h0 : 0 < (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) := by
      rw [this]; positivity
    rw [e] at h0
    exact Nat.pos_of_mul_pos_left h0
  rw [e] at h
  exact le_trans (Nat.le_mul_of_pos_right _ hpos) h

theorem sr2lnkrpd2_hIX :
    sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have h := sr2lnkrpd2_nTag_le_X hk hL nc om hnc hη hN hpre
  have hZ : ∀ g, (sr2lnkreZ hk hL nc om η N es).hi g ≤ (sr2lnkreΓ hk hL nc om η N es).tg g ∧
      (sr2lnkreZ hk hL nc om η N es).yi g ≤ (sr2lnkreΓ hk hL nc om η N es).ch g :=
    fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g
  have e := sr2lnkrpd_nTag_eq (sr2lnkreZ hk hL nc om η N es) hZ (sr2lnksT L nc η N es)
  rw [e] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (sr2lnkrpd_nFam_pos _ _)) h

theorem sr2lnkrpd2_hRV :
    numR < (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  exact sr2lnks_numR_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om hpre.size.1

theorem sr2lnkrpd2_hxX : ∀ j : Fin numJ, (π j).val ≤ sr2lnkrpd2X L nc η N := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hN2 : 2 ≤ N := le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have htl : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
    have h := sr2lnkv_tlog hk hL nc hnc hη hdom
    have hM := sr2lnkM_pos L
    nlinarith
  have hPlt := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om
    hpre.pool.2.2.2.2.2.1
  have hPA : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N :=
    (sr2lnkw_PA_le hks _).trans (sr2lnkw_two_pow_le hN2 htl _)
  intro j
  have h1 := (π j).isLt
  have h2 : nP < (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) := hPlt
  exact (Nat.lt_of_lt_of_le (h1.trans h2) hPA).le

end Sz


end Cs

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`: the class table fill hypothesis (`ModSr2LayNestedKindRamFrDoneTc`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vC`**: `Sr2lnkrfWrDrV` of the PCL table: the class expression
`sr2lnkrfWrClE` has value `tag t a + PA t · v` at every `(v, a)` with `v < numR`, `a < nPv`, for every
memory that agrees with the entry memory on the driver's read cells. All the word and address
bounds are hypotheses (`≤ W`, `< S`); `Sr2lnkrfdMF` is the memory fact bundle.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Tc

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 8000000 in
/-- **The class table hypothesis.** -/
theorem sr2lnkrfd_vC {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) {M X : ℕ}
    (SW : (S : ℤ) ≤ W) (MW : (M : ℤ) ≤ W) (SM : S ≤ M)
    (CS : PHI + 7 < S) (PS : P + (sr2lnkrmM L.nb + 14) < S) (FRS : FR < S)
    (bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ M)
    (kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S)
    (P3S : P + 3 < S) (hnPv : nPv ≤ X)
    (hW : ((16 * sr2lnkrtEdStM (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
      0 (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnksT L nc η N es)
      (sr2lnkreFA L nc).wl.length 0 (sr2lnkrfdWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod 0 X : ℕ) : ℤ) ≤ W)
    (hWc : (((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * (numR + 1) : ℕ) : ℤ) ≤ W)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfWrClE (sr2lnkrmM L.nb) (sr2lnkreFA L nc) (sr2lnkreΛ L))
      numR nPv
      (fun v a => (sr2lnkreΓ hk hL nc om η N es).tag (sr2lnksT L nc η N es) a +
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * v)
      (sr2lnkrtEdStTgT (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
        (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
        ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 720) := by
  intro ν hν l₁ h₁ l₂ h₂
  have hF' := hF.rd hν hPB hP
  have HP := sr2lnkrfd_PH hk hL nc om hη hX hdom hF'.seg SW MW SM hF'.c6 hF'.c7 CS PS
    (fun k hk' => Or.inl (by omega)) hP FRS bd
  have hPA := sr2lnkrfd_pa hk hL nc om hη hX hdom hF'.seg
  have ksle := (sr2lnkreΓ hk hL nc om η N es).ks_le
  have e := Sr2lnkrexG.sr2lnkrfWrClE_gP (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (sr2lnkrfdFA_kH hk hL nc om η N es) HP (by rfl) (by rfl) (by rfl)
    (fun g hg => sr2lnkrfd_ks hk hL nc om hη hX hdom hF'.seg hg) kS Kc0 (fun g _ => ksle g)
    (env := [0, 0, 0, l₁, l₂, PHI, PB]) (v := l₁) (a := l₂) (X := X) rfl rfl rfl rfl
    (by have := h₂; omega) hPA P3S hW (by
      refine le_trans ?_ hWc
      exact_mod_cast Nat.mul_le_mul_left _ (by omega))
  exact e
end Tc

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`: the expression constants `eH`, `eC` (`ModSr2LayNestedKindRamFrDoneN1e`)

Prefix `sr2lnkrfd`. Exactly the expressions in the conclusions of `sr2lnkrfd_vH`, `sr2lnkrfd_vC`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The header expression (`sr2lnkrfd_vH`, with `eIe = sr2lnkrfdIeX L nc`). -/
noncomputable def sr2lnkrfdEH (L : Sr2LaySpec) (nc : ℕ) : Sr2lnkrexE :=
  sr2lnkrfdHeE (sr2lnkrmM L.nb) (sr2lnkrfdIeX L nc) (sr2lnkrfdFO L nc) (sr2lnkreFV L nc)
    (sr2lnkreFA L nc) (sr2lnkrfdFR L nc) (sr2lnkrfdFM L nc) (sr2lnkrfdFJ L nc) (sr2lnkreΛ L)
    (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 0))
    (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 1))
    (sr2lnkrfdPrE 7 8 (sr2lnkreΛ L).kOff L.nb 14 (sr2lnkrfdUL L nc 2))

/-- The PCL expression (`sr2lnkrfd_vC`). -/
noncomputable def sr2lnkrfdEC (L : Sr2LaySpec) (nc : ℕ) : Sr2lnkrexE :=
  sr2lnkrfWrClE (sr2lnkrmM L.nb) (sr2lnkreFA L nc) (sr2lnkreΛ L)

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the PCL table (`ModSr2LayNestedKindRamFrDoneN1c`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vC_nums`**: all numeric hypotheses of `sr2lnkrfd_vC` (with `M := S`)
from `sr2lnkrfdNmC * Zb ≤ W`, `Zb ≤ S ≤ W`, address facts and `X`-bounds.
-/

namespace APSPResearch.Modular.SharedRows

section N1c

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2lnkrfd_vC_nums {W : ℤ} {S X PHI P FR numR nPv : ℕ}
    (hSW : (S : ℤ) ≤ W)
    (hZS : sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb ≤ S)
    (hZW : ((sr2lnkrfdNmC * sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb : ℕ) : ℤ) ≤ W)
    (hCS : PHI + 14 ≤ S) (hPS : P + (sr2lnkrmM L.nb + 32) + L.nb + 4 ≤ S) (hFR : FR < S)
    (hnPv : nPv ≤ X) (hR : numR ≤ X)
    (hPAX : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ X) :
    PHI + 7 < S ∧ P + (sr2lnkrmM L.nb + 14) < S ∧ FR < S ∧
    sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ S ∧
    P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S ∧ P + 3 < S ∧ nPv ≤ X ∧
    ((16 * sr2lnkrtEdStM (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
      0 (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnksT L nc η N es)
      (sr2lnkreFA L nc).wl.length 0 (sr2lnkrfdWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod 0 X : ℕ) : ℤ) ≤ W ∧
    (((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * (numR + 1) : ℕ) : ℤ) ≤ W := by
  unfold sr2lnkrfdNmZ sr2lnkrfdNmCst at hZS hZW
  unfold sr2lnkrfdNmC at hZW
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  have hmul : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * (numR + 1) ≤
      (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + X * X := by
    have := Nat.mul_le_mul hPAX hR
    nlinarith
  have hbd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ S := by
    clear hZW hmul; omega
  have k1 : 16 * sr2lnkrtEdStM (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
      0 (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnksT L nc η N es)
      (sr2lnkreFA L nc).wl.length 0 (sr2lnkrfdWm L nc)
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod 0 X ≤
      4000 * (sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb) := by
    clear hZW hZS hmul hbd
    unfold sr2lnkrfdNmZ sr2lnkrfdNmCst sr2lnkrtEdStM sr2lnkrexrB
    simp only [sr2lnkreΛ, sr2lnkreFA]
    simp
    omega
  have k2 : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * (numR + 1) ≤
      4000 * (sr2lnkrfdNmZ (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkrfdFO L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks).prod
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 0)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 1)
      (sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) 2)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 0).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 1).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      (∏ g ∈ Finset.range L.nb, (sr2lnkrfdUL L nc 2).getD g 0 ^ (sr2lnkreΓ hk hL nc om η N es).ks g)
      X (sr2lnkrfdWm L nc) (sr2lnkrfdNmCst L nc) L.nb) := by
    clear hZW hZS hbd k1
    unfold sr2lnkrfdNmZ sr2lnkrfdNmCst
    omega
  refine ⟨by clear hZW hmul k1 k2; omega, by clear hZW hmul k1 k2; omega, hFR, hbd,
    by clear hZW hmul k1 k2; omega, by clear hZW hmul k1 k2; omega, hnPv,
    le_trans (by exact_mod_cast k1) hZW, le_trans (by exact_mod_cast k2) hZW⟩

end N1c

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the header (`ModSr2LayNestedKindRamFrDoneN1h`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vH_nums`**: all numeric hypotheses of `sr2lnkrfd_vH` (with `M := S`,
`wm := sr2lnkrfdWm L nc`) from `Z = sr2lnkrfdNmZo … X ≤ S`, `S + C * Z ≤ W`, address facts and the
`X`-bounds on the sizes.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section N1h

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- A radix family word bound, abstractly (`nk ∈ {1,2,4,5}`). -/
theorem sr2lnkrfd_nmH_pvb {t Kc nb nk len wm pr Z : ℕ} (hnk : nk = 1 ∨ nk = 2 ∨ nk = 4 ∨ nk = 5)
    (hlen : len = nk * nb) (h1 : 1 ≤ Z) (ht : t ≤ Z) (hK : Kc ≤ Z) (hb : nb ≤ Z)
    (htn : t * nb ≤ Z) (htk : t * nb * Kc ≤ Z) (hp : 2 ^ wm ≤ Z) (hw : wm ≤ Z) (hpr : pr ≤ Z) :
    sr2lnkrexrB (t * nb * Kc * nk) Kc nb nk len wm + t * nb * Kc * nk + t * nb * Kc + t * nb + t + pr
      ≤ 4000 * Z := by
  unfold sr2lnkrexrB
  subst hlen
  rcases hnk with rfl | rfl | rfl | rfl <;> omega

theorem sr2lnkrfd_nmH_pvb' {F : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {t Kc wm pr Z : ℕ}
    (hnk : F.nk = 1 ∨ F.nk = 2 ∨ F.nk = 4 ∨ F.nk = 5) (hlen : F.wl.length = F.nk * Λ.G)
    (h1 : 1 ≤ Z) (ht : t ≤ Z) (hK : Kc ≤ Z) (hb : Λ.G ≤ Z)
    (htn : t * Λ.G ≤ Z) (htk : t * Λ.G * Kc ≤ Z) (hp : 2 ^ wm ≤ Z) (hw : wm ≤ Z) (hpr : pr ≤ Z) :
    sr2lnkrexrB (t * Λ.G * Kc * F.nk) Kc Λ.G F.nk F.wl.length wm + t * Λ.G * Kc * F.nk +
      t * Λ.G * Kc + t * Λ.G + t + pr ≤ 4000 * Z :=
  sr2lnkrfd_nmH_pvb hnk hlen h1 ht hK hb htn htk hp hw hpr

structure Sr2lnkrfdVHN {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (W : ℤ)
  (S PHI P FR numR numJ nPv nP OUT ieV : ℕ) : Prop where
  SW : (S : ℤ) ≤ W
  CS : PHI + 13 < S
  PS : P + (sr2lnkrmM L.nb + 14) < S
  FRS : FR < S
  bd : sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ S
  kS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S
  bJ : (numJ : ℤ) ≤ W
  bR : (numR : ℤ) ≤ W
  bP : (nPv : ℤ) ≤ W
  bO : (OUT : ℤ) ≤ W
  hWP : (nP : ℤ) ≤ W
  BO : Sr2lnkrfdPvB W (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  BV : Sr2lnkrfdPvB W (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  BA : Sr2lnkrfdPvB W (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  BR : Sr2lnkrfdPvB W (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  BM : Sr2lnkrfdPvB W (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  BJ : Sr2lnkrfdPvB W (sr2lnkrfdFJ L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdWm L nc)
  hPr : ∀ κ < 3, (∀ y ∈ sr2lnkrfdUL L nc κ, (y : ℤ) ≤ W) ∧
      ((sr2lnkrfdUL L nc κ).length : ℤ) ≤ W ∧
      ((sr2lnkreΓ hk hL nc om η N es).Kc : ℤ) + 1 ≤ W ∧ (L.nb : ℤ) + 1 ≤ W ∧
      (sr2lnksT L nc η N es : ℤ) + 1 ≤ W ∧ ((sr2lnkreΛ L).kOff : ℤ) ≤ W ∧
      ((∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^
        (sr2lnkreΓ hk hL nc om η N es).ks g : ℕ) : ℤ) ≤ W ∧
      ((sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ : ℕ) : ℤ) ≤ W
  hLd1 : ((16 * (numR + ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W
  hLd2 : ((16 * (nPv + ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W
  hLd3 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W
  hLd4 : ((16 * (numJ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W
  hnBin : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 : ℕ) : ℤ) ≤ W
  hnRow : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 3 : ℕ) : ℤ) ≤ W
  hnMid : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 4 : ℕ) : ℤ) ≤ W
  hWad : ((OUT + 12 + 3 * (numR * nPv) + numR * numJ : ℕ) : ℤ) ≤ W
  hWcl : ((sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 9 : ℕ) : ℤ) ≤ W
  htW : (sr2lnksT L nc η N es : ℤ) ≤ W
  h12 : (12 : ℤ) ≤ W

set_option maxHeartbeats 8000000 in
theorem sr2lnkrfd_vH_nums {W : ℤ} {S X Z PHI P FR numR numJ nPv nP OUT ieV : ℕ}
    (hZd : Z = sr2lnkrfdNmZo hk hL nc om η N es X) (hZS : Z ≤ S)
    (hZW : ((S + sr2lnkrfdNmC * Z : ℕ) : ℤ) ≤ W)
    (hCS : PHI + 14 ≤ S) (hPS : P + (sr2lnkrmM L.nb + 32) + L.nb + 4 ≤ S) (hFR : FR < S)
    (hOUT : OUT ≤ S) (hJ : numJ ≤ X) (hR : numR ≤ X) (hP : nPv ≤ X) (hnPX : nP ≤ X)
    (hpAX : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hB2 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 2 ≤ X)
    (hB3 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 3 ≤ X)
    (hB4 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 4 ≤ X) :
    Sr2lnkrfdVHN hk hL nc om η N es W S PHI P FR numR numJ nPv nP OUT ieV := by
  have hC : sr2lnkrfdNmC = 4000 := rfl
  rw [hC] at hZW
  obtain ⟨h1, ht, hK, htn, htk, hnT, hnF, hnB, hPA, hpO, hpV, hpA, hpR, hpM, hpJ, hq0, hq1, hq2,
    hu0, hu1, hu2, hXZ, hXX, hp, hw, hnb, hrm, hs0, hs1, hs2, hbd5, hCie⟩ :=
    sr2lnkrfdNmZ_atoms (L := L) (nc := nc) hZd
  have hy : ∀ n : ℕ, n ≤ S + 4000 * Z → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hZW
  have hCZ : ((4000 * Z : ℕ) : ℤ) ≤ W := hy _ (by omega)
  have hyz : ∀ n : ℕ, n ≤ Z → (n : ℤ) ≤ W := fun n hn => hy n (by omega)
  clear hZW hZd
  have m1 : numR * nPv ≤ X * X := Nat.mul_le_mul hR hP
  have m2 : numR * numJ ≤ X * X := Nat.mul_le_mul hR hJ
  have m3 := Nat.mul_le_mul hpAX hR
  have hd : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have e9 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es) ieV OUT numR numJ nPv nP 9 =
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod * numR := rfl
  have hpv : ∀ {F : Sr2lnkrexrF}, (F.nk = 1 ∨ F.nk = 2 ∨ F.nk = 4 ∨ F.nk = 5) →
      F.wl.length = F.nk * (sr2lnkreΛ L).G → ∀ {pr : ℕ}, pr ≤ Z →
      ((sr2lnkrexrB (sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * F.nk)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΛ L).G F.nk F.wl.length (sr2lnkrfdWm L nc) +
        sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * F.nk +
        sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc +
        sr2lnksT L nc η N es * (sr2lnkreΛ L).G + sr2lnksT L nc η N es + pr : ℕ) : ℤ) ≤ W :=
    fun {F} hnk hlen {pr} hpr => by
      have key := sr2lnkrfd_nmH_pvb' (F := F) (Λ := sr2lnkreΛ L) (wm := sr2lnkrfdWm L nc) hnk hlen
        h1 ht hK hnb htn htk hp hw hpr
      exact le_trans (by exact_mod_cast key) hCZ
  refine ⟨hy S (by omega), by omega, by omega, by omega, by omega, by omega, hyz _ (by omega),
    hyz _ (by omega), hyz _ (by omega), hy _ (by omega), hyz _ (by omega),
    ⟨fun y hy' => sr2lnkrfdFO_le L nc hy', hpv (by simp [sr2lnkrfdFO]) (by simp [sr2lnkrfdFO, sr2lnkreΛ]) hpO⟩,
    ⟨fun y hy' => le_trans (sr2lnkreFV_le nc hy') (sr2lnkrfdWm_ge nc),
      hpv (by simp [sr2lnkreFV]) (by simp [sr2lnkreFV, sr2lnkreΛ]) hpV⟩,
    ⟨fun y hy' => le_trans (sr2lnkreFA_le nc hy') (sr2lnkrfdWm_ge nc),
      hpv (by simp [sr2lnkreFA]) (by simp [sr2lnkreFA, sr2lnkreΛ]) hpA⟩,
    ⟨fun y hy' => sr2lnkrfdFR_le L nc hy', hpv (by simp [sr2lnkrfdFR]) (by simp [sr2lnkrfdFR, sr2lnkreΛ]) hpR⟩,
    ⟨fun y hy' => sr2lnkrfdFM_le L nc hy', hpv (by simp [sr2lnkrfdFM]) (by simp [sr2lnkrfdFM, sr2lnkreΛ]) hpM⟩,
    ⟨fun y hy' => sr2lnkrfdFJ_le L nc hy', hpv (by simp [sr2lnkrfdFJ]) (by simp [sr2lnkrfdFJ, sr2lnkreΛ]) hpJ⟩,
    ?_, hy _ (by omega), hy _ (by omega), hy _ (by omega), hy _ (by omega),
    hy _ (by omega), hy _ (by omega), hy _ (by omega), hy _ (by omega), hy _ (by rw [e9]; omega),
    hyz _ (by omega), by have := hy 12 (by omega); exact_mod_cast this⟩
  intro κ hκ
  have hlen := sr2lnkrfdUL_length (L := L) nc κ hκ
  have hsκ : (sr2lnkrfdUL L nc κ).sum ≤ Z := by interval_cases κ <;> assumption
  have huκ : (∏ g ∈ range L.nb, (sr2lnkrfdUL L nc κ).getD g 0 ^
      (sr2lnkreΓ hk hL nc om η N es).ks g) ≤ Z := by interval_cases κ <;> assumption
  have hqκ : sr2lnkrfdPrV hk hL nc om (η := η) (N := N) (es := es) κ ≤ Z := by
    interval_cases κ <;> assumption
  refine ⟨fun y hy' => hyz y (le_trans (List.le_sum_of_mem hy') hsκ), hyz _ (by omega),
    by have := hy ((sr2lnkreΓ hk hL nc om η N es).Kc + 1) (by omega); exact_mod_cast this,
    by have := hy (L.nb + 1) (by omega); exact_mod_cast this,
    by have := hy (sr2lnksT L nc η N es + 1) (by omega); exact_mod_cast this,
    hy _ (by show sr2lnkrmM L.nb + 32 ≤ _; omega), hyz _ huκ, hyz _ hqκ⟩

/-- Numeric side conditions of `sr2lnkrfd_hIe` (all constants of `(L, nc)`). -/
theorem sr2lnkrfd_hIe_nums {W : ℤ} {S X Z : ℕ}
    (hZd : Z = sr2lnkrfdNmZo hk hL nc om η N es X)
    (hZW : ((S + sr2lnkrfdNmC * Z : ℕ) : ℤ) ≤ W)
    (hksB : ∀ j, (sr2lnkreΓ hk hL nc om η N es).ks j < 2 ^ sr2lnkB L) :
    ((sr2lnkrfdIeCode (2 ^ sr2lnkB L) L.nb (sr2lnkreΓ hk hL nc om η N es).ks : ℕ) : ℤ) ≤ W ∧
    ((2 ^ (sr2lnkB L * L.nb) + sr2lnkB L * L.nb + 1 : ℕ) : ℤ) ≤ W ∧ (L.nb : ℤ) + 1 ≤ W ∧
    ((sr2lnkrmM L.nb + 32 : ℕ) : ℤ) ≤ W ∧ (∀ y ∈ sr2lnkrfdIeTb L nc, (y : ℤ) ≤ W) ∧
    ((sr2lnkrfdIeTb L nc).length : ℤ) ≤ W := by
  have hC : sr2lnkrfdNmC = 4000 := rfl
  rw [hC] at hZW
  obtain ⟨h1, ht, hK, htn, htk, hnT, hnF, hnB, hPA, hpO, hpV, hpA, hpR, hpM, hpJ, hq0, hq1, hq2,
    hu0, hu1, hu2, hXZ, hXX, hp, hw, hnb, hrm, hs0, hs1, hs2, hbd5, hCie⟩ :=
    sr2lnkrfdNmZ_atoms (L := L) (nc := nc) hZd
  have hy : ∀ n : ℕ, n ≤ S + 4000 * Z → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hZW
  have hlt := sr2lnkrfdIe_lt (2 ^ sr2lnkB L) L.nb (sr2lnkreΓ hk hL nc om η N es).ks
    (fun j _ => hksB j)
  have hpw : (2 ^ sr2lnkB L) ^ L.nb = 2 ^ (sr2lnkB L * L.nb) := (pow_mul _ _ _).symm
  clear hZd hZW
  unfold sr2lnkrfdNmCie at hCie
  refine ⟨hy _ (by omega), hy _ (by omega), by have := hy (L.nb + 1) (by omega); exact_mod_cast this,
    hy _ (by omega), fun y hy' => hy y (le_trans (List.le_sum_of_mem hy') (by omega)),
    hy _ (by omega)⟩

end N1h

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the ROW table (`ModSr2LayNestedKindRamFrDoneN2c`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vR_nums`**: all numeric hypotheses of `sr2lnkrfd_vR` (with `M := S`) from
`4000 * Z2 ≤ W`, `S ≤ W`, `P + 2 * Z2 + K2 ≤ S` and the size fact `nRow ≤ X`.
-/

namespace APSPResearch.Modular.SharedRows

section N2c

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lnkrfd_vR_nums {W : ℤ} {S PB D PHI P X numR nPv : ℕ}
    (hSW : (S : ℤ) ≤ W)
    (hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W)
    (hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S)
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hRow : (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) *
      (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X) :
    PHI + 7 < S ∧ P + (sr2lnkrmM L.nb + 14) < S ∧
    sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ S ∧
    P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S ∧
    Sr2lnkrfdKH L nc om 1 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) (sr2lnkrfdWm L nc) P (sr2lnksT L nc η N es) X S ∧
    sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2 +
      (sr2lnkreΓ hk hL nc om η N es).Kc + L.nb + 4 ≤ S ∧
    ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 2 (sr2lnkrfdFR L nc).wl.length (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 2 +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFR L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc : ℕ) : ℤ) ≤ W ∧
    (∀ v < numR, ∀ a < nPv,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1) (sr2lnksT L nc η N es)
      ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a) : ℕ) : ℤ) ≤ W) := by
  have hKH := sr2lnkrfd_KH_nums hk hL nc om (κ := 1) (by norm_num) hSW hZW hS
  have A := sr2lnkrfdZ2_at hk hL nc om (η := η) (N := N) (es := es) X
  n2at A
  generalize sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X = Z at *
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  have hnb := hL.nb_pos
  have u1 := sr2lnkrfdFR_wl_length (L := L) nc
  unfold sr2lnkrfdN2K at hS
  refine ⟨by omega, by omega, by omega, by omega, hKH, by omega, ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr ?_) hZW
    unfold sr2lnkrexrB
    rw [u1]
    omega
  · intro v hv a ha
    have := sr2lnkrfd_rowV_lt (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) v a
    refine le_trans (Nat.cast_le.mpr ?_) hSW
    omega

end N2c

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`: numeric side conditions of the MID table (`ModSr2LayNestedKindRamFrDoneN2d`)

Prefix `sr2lnkrfd`. **`sr2lnkrfd_vM_nums`**: all numeric hypotheses of `sr2lnkrfd_vM` (with `M := S`).
-/

namespace APSPResearch.Modular.SharedRows

section N2d

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lnkrfd_vM_nums {W : ℤ} {S PB D PHI P X numR numJ nP POOL OUT : ℕ} {aOf : ℕ → ℕ}
    (hSW : (S : ℤ) ≤ W)
    (hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W)
    (hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S)
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P) (hPO : POOL + numJ ≤ OUT) (hOP : OUT ≤ PHI)
    (hjX : numJ ≤ X) (hnPX : nP ≤ X) (haX : ∀ j < numJ, aOf j ≤ X)
    (hMid : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
      (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) ≤ X)
    (hMidB : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
      (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) *
      (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X) :
    PHI + 13 < S ∧ P + (sr2lnkrmM L.nb + 14) < S ∧
    sr2lnksT L nc η N es + (sr2lnkreΓ hk hL nc om η N es).Kc +
        (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) +
        (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) ≤ S ∧
    P + (sr2lnkrmM L.nb + 32) + L.nb ≤ S ∧ POOL + numJ ≤ S ∧
    ((POOL + numJ : ℕ) : ℤ) ≤ W ∧ (numJ : ℤ) ≤ W ∧ (∀ j < numJ, ((aOf j : ℕ) : ℤ) ≤ W) ∧
    (nP : ℤ) ≤ W ∧
    ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ W ∧
    ((16 * (numJ / nP + ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 2) : ℕ) : ℤ) ≤ W ∧
    ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFJ L nc).nk)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnkrfdFJ L nc).nk (sr2lnkrfdFJ L nc).wl.length
      (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFJ L nc).nk +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod : ℕ) : ℤ) ≤ W ∧
    ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFM L nc).nk)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb (sr2lnkrfdFM L nc).nk (sr2lnkrfdFM L nc).wl.length
      (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkrfdFM L nc).nk +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod : ℕ) : ℤ) ≤ W ∧
    (∀ j < numJ, ((((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod *
      (j / nP / ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod) : ℕ) : ℤ) ≤ W) ∧
    (∀ j < numJ, (((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP)
      (aOf j) : ℕ) : ℤ) ≤ W) ∧
    Sr2lnkrfdKH L nc om 2 W (sr2lnkreΓ hk hL nc om η N es) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
      (sr2lnkreΛ L) (sr2lnkrfdWm L nc) P (sr2lnksT L nc η N es) X S ∧
    sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4 +
      (sr2lnkreΓ hk hL nc om η N es).Kc + L.nb + 6 ≤ S ∧
    ((sr2lnkrtEdDwB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 1)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 1 (sr2lnkrfdFJ L nc).wl.length (sr2lnkrfdWm L nc)
      (sr2lnksT L nc η N es)
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod X : ℕ) : ℤ) ≤ W ∧
    ((sr2lnkrexrB (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4)
      (sr2lnkreΓ hk hL nc om η N es).Kc L.nb 4 (sr2lnkrfdFM L nc).wl.length (sr2lnkrfdWm L nc) +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 4 +
      sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc +
      sr2lnksT L nc η N es * L.nb + sr2lnksT L nc η N es +
      ((sr2lnkrfdFM L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc : ℕ) : ℤ) ≤ W ∧
    (∀ v < numR, ∀ j < numJ,
      ((sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2) (sr2lnksT L nc η N es)
      ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP) (aOf j))
      (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j)) : ℕ) : ℤ) ≤ W) := by
  have hKH := sr2lnkrfd_KH_nums hk hL nc om (κ := 2) (by norm_num) hSW hZW hS
  have A := sr2lnkrfdZ2_at hk hL nc om (η := η) (N := N) (es := es) X
  n2at A
  have eM := sr2lnkrfd_hv_prod_PM hk hL nc om (η := η) (N := N) (es := es)
  have eJ := sr2lnkrfd_hv_prod_PJ hk hL nc om (η := η) (N := N) (es := es)
  generalize sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X = Z at *
  have hp2 : 0 < 2 ^ sr2lnkrfdWm L nc := by positivity
  have hnb := hL.nb_pos
  have uM := sr2lnkrfdFM_wl_length (L := L) nc
  have uJ := sr2lnkrfdFJ_wl_length (L := L) nc
  have uA := sr2lnkrfdFA_wl_length (L := L) nc
  have nkJ : (sr2lnkrfdFJ L nc).nk = 1 := rfl
  have nkM : (sr2lnkrfdFM L nc).nk = 4 := rfl
  unfold sr2lnkrfdN2K at hS
  have cast : ∀ x : ℕ, x ≤ 4000 * Z → (x : ℤ) ≤ W := fun x hx =>
    le_trans (Nat.cast_le.mpr hx) hZW
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hKH, by omega, ?_, ?_, ?_⟩
  · exact le_trans (Nat.cast_le.mpr (by omega)) hSW
  · exact cast _ (by omega)
  · intro j hj; exact cast _ (by have := haX j hj; omega)
  · exact cast _ (by omega)
  · exact cast _ (by omega)
  · have := Nat.div_le_self numJ nP
    exact cast _ (by omega)
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [uJ, nkJ]; omega
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [uM, nkM]; omega
  · intro j hj
    refine cast _ ?_
    have h1 : j / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) ≤
        numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) :=
      Nat.div_le_div_right (Nat.div_le_div_right hj.le)
    have h2 := Nat.mul_le_mul_left ((sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es)) h1
    rw [eM, eJ]
    rw [Nat.mul_add, Nat.mul_one] at hMid
    omega
  · intro j hj
    refine cast _ ?_
    have := sr2lnkrfd_mpre_lt (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) numJ nP j (aOf j) hj
    omega
  · refine cast _ ?_
    unfold sr2lnkrtEdDwB sr2lnkrexrB
    rw [uJ]; omega
  · refine cast _ ?_
    unfold sr2lnkrexrB
    rw [uM]; omega
  · intro v hv j hj
    have := sr2lnkrfd_midV_lt (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) numJ nP j (aOf j) v hj
    exact le_trans (Nat.cast_le.mpr (by omega)) hSW

end N2d

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: table wrappers (`ModSr2LayNestedKindRamFrDonePkM1`)
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light


section PkM1D

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- The time of the header table (`sr2lnkrfd_vH`), as a function of the four sizes. -/
noncomputable def sr2lnkrfdPkTH (numR nPv numJ nP : ℕ) : ℕ :=
  sr2lnkrfdHeT (sr2lnkrfdIeT L nc)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 0).length)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 1).length)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 2).length)
    (sr2lnkrfdPvT (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFJ L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrexmLdT numR ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (sr2lnkrexmLdT nPv ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (sr2lnkrexmLdT numJ nP)
    (sr2lnkrexmLdT (numJ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)


omit hk hL in
/-- The ROW expression (`sr2lnkrfd_vR`). -/
noncomputable def sr2lnkrfdER (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : Sr2lnkrexE :=
  sr2lnkrfdRowE (sr2lnkrmM L.nb) (sr2lnkrfdFR L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
    (sr2lnkreΛ L) (sr2lnkrfdUL L nc 1) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
    (sr2lnkrfW12Meta L nc)

omit hk hL in
/-- The MID expression (`sr2lnkrfd_vM`). -/
noncomputable def sr2lnkrfdEM (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : Sr2lnkrexE :=
  sr2lnkrfdMidE (sr2lnkrmM L.nb) (sr2lnkrfdFM L nc) (sr2lnkrfdFJ L nc) (sr2lnkreFV L nc)
    (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc)
    (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc)

omit hk hL in
/-- The BIN expression (`sr2lnkrfd_vB'`). -/
noncomputable def sr2lnkrfdEB (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : Sr2lnkrexE :=
  sr2lnkrfdBinE (sr2lnkrmM L.nb) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreWF L nc)
    (sr2lnkreWO L nc) (sr2lnkreHY L nc) (sr2lnkrfdFO L nc) (sr2lnkreFV L nc) (sr2lnkreFA L nc)
    (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkreΛ L) (sr2lnkrfdUL L nc 0) (sr2lnkrfdDN L nc)
    (sr2lnkrfW12Tab L nc om) (sr2lnkrfW12Meta L nc)

end PkM1D

section PkM1

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
  (hX : Sr2lnkrbXOk L.nb nX ssX) {N : ℕ} {es : List ℕ} (hdom : S0.dom (es.map (srExchRate N)))

include hη hX hdom

set_option maxHeartbeats 16000000 in
theorem sr2lnkrfd_pk_vC {W : ℤ} {S PB D X ZB : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hZ : sr2lnkrfdNmZo hk hL nc om η N es X ≤ ZB)
    (hSZ : P + 5 * ZB + sr2lnkrfdN2K nc om ≤ S) (hW : ((S + 4000 * ZB : ℕ) : ℤ) ≤ W)
    (hCS : PHI + 14 ≤ S) (hPS : P + (sr2lnkrmM L.nb + 32) + L.nb + 4 ≤ S) (hFR : FR < S)
    (hnPv : nPv ≤ X) (hR : numR ≤ X)
    (hPAX : (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ X)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfWrClE (sr2lnkrmM L.nb) (sr2lnkreFA L nc) (sr2lnkreΛ L))
      numR nPv
      (fun v a => (sr2lnkreΓ hk hL nc om η N es).tag (sr2lnksT L nc η N es) a +
        (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * v)
      (sr2lnkrtEdStTgT (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
        (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
        ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 720) := by
  have hSW : (S : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have hZS : sr2lnkrfdNmZo hk hL nc om η N es X ≤ S := by omega
  have hZW : ((sr2lnkrfdNmC * sr2lnkrfdNmZo hk hL nc om η N es X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by unfold sr2lnkrfdNmC; omega : _ ≤ S + 4000 * ZB)) hW
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ :=
    sr2lnkrfd_vC_nums hk hL nc om (X := X) (PHI := PHI) (P := P) (FR := FR) (numR := numR)
      (nPv := nPv) hSW hZS hZW hCS hPS hFR hnPv hR hPAX
  exact sr2lnkrfd_vC hk hL nc om hη hX hdom hF hPB hP (M := S) (X := X) hSW hSW le_rfl c1 c2 c3 c4 c5 c6 c7 c8 c9 Kc0

set_option maxHeartbeats 32000000 in
theorem sr2lnkrfd_pk_vH {W : ℤ} {S PB D X ZB : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hZ : sr2lnkrfdNmZo hk hL nc om η N es X ≤ ZB)
    (hSZ : P + 5 * ZB + sr2lnkrfdN2K nc om ≤ S) (hW : ((S + 4000 * ZB : ℕ) : ℤ) ≤ W)
    (hCS : PHI + 14 ≤ S) (hPS : P + (sr2lnkrmM L.nb + 32) + L.nb + 4 ≤ S) (hFR : FR < S)
    (hOUT : OUT ≤ S) (hJ : numJ ≤ X) (hR : numR ≤ X) (hPv : nPv ≤ X) (hnPX : nP ≤ X) (hnP : 1 ≤ nP)
    (hpAX : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hB2 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es)
      (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) OUT numR numJ nPv nP 2 ≤ X)
    (hB3 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es)
      (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) OUT numR numJ nPv nP 3 ≤ X)
    (hB4 : sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es)
      (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) OUT numR numJ nPv nP 4 ≤ X)
    (hksB : ∀ j, (sr2lnkreΓ hk hL nc om η N es).ks j < 2 ^ sr2lnkB L)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfdEH L nc) 1 12
      (fun _ l₂ => sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es)
        (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) OUT numR numJ nPv nP l₂)
      (sr2lnkrfdPkTH hk hL nc om (η := η) (N := N) (es := es) numR nPv numJ nP) := by
  have hSW : (S : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have hZS : sr2lnkrfdNmZo hk hL nc om η N es X ≤ S := by omega
  have hZW : ((S + sr2lnkrfdNmC * sr2lnkrfdNmZo hk hL nc om η N es X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by unfold sr2lnkrfdNmC; omega : _ ≤ S + 4000 * ZB)) hW
  have N1 := sr2lnkrfd_vH_nums hk hL nc om (W := W) (X := X) (Z := sr2lnkrfdNmZo hk hL nc om η N es X)
    (PHI := PHI) (P := P) (FR := FR) (numR := numR) (numJ := numJ) (nPv := nPv) (nP := nP) (OUT := OUT)
    (ieV := sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) rfl hZS hZW hCS hPS hFR hOUT hJ hR hPv hnPX
    hpAX hB2 hB3 hB4
  have hZW' : ((S + sr2lnkrfdNmC * sr2lnkrfdNmZo hk hL nc om η N es X : ℕ) : ℤ) ≤ W := hZW
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := sr2lnkrfd_hIe_nums hk hL nc om (W := W) (S := S) (X := X)
    (Z := sr2lnkrfdNmZo hk hL nc om η N es X) rfl hZW hksB
  have hIe := sr2lnkrfd_hIe hk hL nc om hη hX hdom hF hPB hP N1.SW N1.kS i1 i2 i3 i4 i5 i6
  exact sr2lnkrfd_vH hk hL nc om hη hX hdom hF hPB hP (M := S) N1.SW N1.SW le_rfl N1.CS N1.PS N1.FRS N1.bd
    N1.kS Kc0 N1.bJ N1.bR N1.bP N1.bO hnP N1.hWP hIe N1.BO N1.BV N1.BA N1.BR N1.BM N1.BJ N1.hPr
    N1.hLd1 N1.hLd2 N1.hLd3 N1.hLd4 N1.hnBin N1.hnRow N1.hnMid N1.hWad N1.hWcl N1.htW N1.h12

set_option maxHeartbeats 32000000 in
theorem sr2lnkrfd_pk_vR {W : ℤ} {S PB D X ZB : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hZ : sr2lnkrfdNmZo hk hL nc om η N es X ≤ ZB)
    (hSZ : P + 5 * ZB + sr2lnkrfdN2K nc om ≤ S) (hW : ((S + 4000 * ZB : ℕ) : ℤ) ≤ W)
    (hFR : FR < S) (hR : numR ≤ X) (hPv : nPv ≤ X)
    (hRow : (sr2lnkreΓ hk hL nc om η N es).PR (sr2lnksT L nc η N es) *
      (sr2lnkfC (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfdER L nc om) numR nPv
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1)
        (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a))
      (sr2lnkrfdRowTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks X) := by
  have hSW : (S : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by
      have : sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X ≤ ZB := hZ
      omega : _ ≤ S + 4000 * ZB)) hW
  have hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S := by
    have : sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X ≤ ZB := hZ
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := sr2lnkrfd_vR_nums hk hL nc om (numR := numR) (nPv := nPv)
    (PHI := PHI) hSW hZW hS hPB hP hRow
  exact sr2lnkrfd_vR hk hL nc om hη hX hdom hF hPB hP (M := S) hSW hSW le_rfl c1 c2 hFR c3 c4 Kc0 hR hPv c5 c6 c7 c8

set_option maxHeartbeats 32000000 in
theorem sr2lnkrfd_pk_vM {W : ℤ} {S PB D X ZB : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hPB : PHI + 14 ≤ PB) (hP : PB + D ≤ P)
    (hZ : sr2lnkrfdNmZo hk hL nc om η N es X ≤ ZB)
    (hSZ : P + 5 * ZB + sr2lnkrfdN2K nc om ≤ S) (hW : ((S + 4000 * ZB : ℕ) : ℤ) ≤ W)
    (hFR : FR < S) (hR : numR ≤ X) (hnP : 1 ≤ nP) (hPO : POOL + numJ ≤ OUT) (hOP : OUT ≤ PHI)
    {aOf : ℕ → ℕ} (hPool : ∀ j < numJ, μ (POOL + j) = (aOf j : ℤ))
    (hjX : numJ ≤ X) (hnPX : nP ≤ X) (haX : ∀ j < numJ, aOf j ≤ X)
    (hMid : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
      (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) ≤ X)
    (hMidB : (sr2lnkreΓ hk hL nc om η N es).PM (sr2lnksT L nc η N es) *
      (numJ / nP / (sr2lnkreΓ hk hL nc om η N es).PJ (sr2lnksT L nc η N es) + 1) *
      (sr2lnkfB (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfdEM L nc om) numR numJ
      (fun v j => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2)
        (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP)
          (aOf j)) (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j)))
      (sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        (sr2lnkreΓ hk hL nc om η N es).ks X numJ nP) := by
  have hSW : (S : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by
      have : sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X ≤ ZB := hZ
      omega : _ ≤ S + 4000 * ZB)) hW
  have hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S := by
    have : sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X ≤ ZB := hZ
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20⟩ :=
    sr2lnkrfd_vM_nums hk hL nc om (numR := numR) (PHI := PHI) (aOf := aOf) hSW hZW hS hPB hP hPO hOP hjX hnPX
      haX hMid hMidB
  exact sr2lnkrfd_vM hk hL nc om hη hX hdom hF hPB hP (M := S) hSW hSW le_rfl c1 c2 hFR c3 c4 Kc0 hR hnP hPO hOP
    c5 aOf hPool haX hjX c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20

set_option maxHeartbeats 64000000 in
theorem sr2lnkrfd_pk_vB {W : ℤ} {S PB D X ZB : ℕ} {μ : ℕ → ℤ} {PHI P FR POOL nP numJ numR nPv OUT : ℕ}
    {t Kc nT nF nB PA wm rad : ℕ} {ks : ℕ → ℕ}
    (ht : t = sr2lnksT L nc η N es) (hKc : Kc = (sr2lnkreΓ hk hL nc om η N es).Kc)
    (hnT : nT = (sr2lnkreZ hk hL nc om η N es).nTag t)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam t)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk t)
    (hks : ks = (sr2lnkreΓ hk hL nc om η N es).ks)
    (hPA : PA = (sr2lnkreΓ hk hL nc om η N es).PA t)
    (hwm : wm = sr2lnkrfdWm L nc)
    (φ : Fin ((sr2lnkreZ hk hL nc om η N es).nd t) → Fin rad)
    (hF : Sr2lnkrfdMF μ PHI P FR POOL nP numJ numR nPv OUT (sr2lnkrfPar L nc η nX ssX N es))
    (hDg : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hPB : PHI + 18 ≤ PB) (hP : PB + D ≤ P)
    (hZ : sr2lnkrfdNmZo hk hL nc om η N es X ≤ ZB)
    (hSZ : P + 5 * ZB + sr2lnkrfdN2K nc om ≤ S) (hW : ((S + 4000 * ZB : ℕ) : ℤ) ≤ W)
    (hFRO : FR + nB * (nT + nF) ≤ OUT) (hOC : OUT ≤ PHI) (hPO : POOL ≤ OUT) (hrad : rad ≤ X)
    (hR : numR ≤ X) (hPv : nPv ≤ X)
    (hDmA : ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hXA : 2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hXT : ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hXF : ((sr2lnkreFF L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X)
    (hTb : sr2lnkreTbK L nc om X + (sr2lnkreTbW L nc om +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod) ≤ S)
    (hwmX : 2 ^ sr2lnkrfdWm L nc ≤ X)
    (hOut : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
      ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) ≤ X)
    (hBin : (sr2lnkreΓ hk hL nc om η N es).PO (sr2lnksT L nc η N es) *
      ((numR / (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) + 1) *
        (nPv / (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) + 1)) *
      (sr2lnkfA (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)).prod ^ sr2lnksT L nc η N es ≤ X)
    (hFR : FR < S)
    (Kc0 : 0 < (sr2lnkreΓ hk hL nc om η N es).Kc) (PA1 : 1 ≤ PA) :
    Sr2lnkrfWrDrV W S OUT PHI PB D μ (sr2lnkrfdEB L nc om) numR nPv
      (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0) t
        ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp t φ) t numR v a)
        (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 t v a))
      (sr2lnkrfdBinTm L nc om t Kc ks X wm (2 ^ sr2lnkrfdWm L nc) PA nT nF nB X (sr2lnkreTbR L nc)) := by
  have hSW : (S : ℤ) ≤ W := le_trans (by exact_mod_cast Nat.le_add_right _ _) hW
  have hZ2 : sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X ≤ ZB := hZ
  have hZW : ((4000 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by omega : _ ≤ S + 4000 * ZB)) hW
  have hS : P + 5 * sr2lnkrfdZ2 hk hL nc om (η := η) (N := N) (es := es) X +
      sr2lnkrfdN2K nc om ≤ S := by omega
  have hPB' : PHI + 14 ≤ PB := by omega
  have Kc0' : 0 < Kc := hKc ▸ Kc0
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := sr2lnkrfd_vB_nums hk hL nc om (numR := numR)
    (nPv := nPv) (V := 2 ^ sr2lnkrfdWm L nc) (PHI := PHI) (P := P) ht hKc hnT hnF hnB hks hPA hwm φ hSW hZW hS hPB' hP le_rfl hwmX
    hOut hBin
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ :=
    sr2lnkrfd_SvH_nums hk hL nc om (Wm := sr2lnkreTbW L nc om +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (Dm := X) (C := PHI) (OUT := OUT) (POOL := POOL) (FR := FR) (dg := Sr2lnkdSplit.dig φ)
    ht hKc hnT hnF hnB hks hPA hwm φ (fun _ => rfl) hSW hZW hS hFRO hOC (by omega) hP hPO hrad hDmA hXA hXT hXF
    (by omega) (by omega) hTb
  have hSv := sr2lnkrfd_hSv' hk hL nc om hη hX hdom (Wm := sr2lnkreTbW L nc om +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (Dm := X) (dg := Sr2lnkdSplit.dig φ) (M := S) (hwmG := by rw [hwm]; unfold sr2lnkrfdWm; omega)
    ht hKc hnT hnF hnB hks hPA hSW hSW s1 s2 hP s17 s3 s4 s5 Kc0' le_rfl s7 PA1 s6 s8 s9 s10 s11 s12 s13 s14 s15 s16
    φ (fun _ => rfl) hF hDg hFRO hOC (by omega)
  exact sr2lnkrfd_vB' hk hL nc om (nP := nP) (numJ := numJ) (Wm := sr2lnkreTbW L nc om +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod +
      2 ^ sr2lnkrfdWm L nc * ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
        (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (M := S) (Dm := X) (V := 2 ^ sr2lnkrfdWm L nc) (dg := Sr2lnkdSplit.dig φ) ht hKc hnT hnF hnB hks hPA hwm φ (fun _ => rfl) hF.c11
    hPB' hSv hFR b1 b2 hR hPv b3 b4 b5 b6 b7 b8 b9 b10 b11

end PkM1

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: constants and coverage (`ModSr2LayNestedKindRamFrDonePkM2`)

Prefix `sr2lnkrfd`. Layout constants of the frame writer: `D` (staging size), `Z` (word/cell budget),
`Cells`, `c0`, `d0`; the facts `Kc ≤ nb B`, `|Φ| ≤ PhB`, and the `bnd` coverage.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section PkM2D

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

omit hk hL in
/-- **The staging size `D`** of the driver (covers the depth of the five expressions). -/
noncomputable def sr2lnkrfdPkD (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : ℕ :=
  7 + sr2lnkrexDep (sr2lnkrfdEH L nc) + sr2lnkrexDep (sr2lnkrfdEC L nc) +
    sr2lnkrexDep (sr2lnkrfdEB L nc om) + sr2lnkrexDep (sr2lnkrfdER L nc om) +
    sr2lnkrexDep (sr2lnkrfdEM L nc om)

omit hk hL in
/-- A constant bound for `|Φ|` over the menu. -/
noncomputable def sr2lnkrfdPkPhB (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ((sr2lnkMenu L (sr2lnkpN L nc)).map fun e =>
    (sr2lnkfA e).prod * (sr2lnkfB e).prod * (sr2lnkfC e).prod).sum

omit hk hL in
/-- The bound on `Kc`. -/
noncomputable def sr2lnkrfdPkKM (L : Sr2LaySpec) : ℕ := L.nb * sr2lnkB L

omit hk hL in
/-- The word bound of the `Φ` stage over all `Kc ≤ KM`. -/
noncomputable def sr2lnkrfdPkWM (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ∑ k ∈ range (sr2lnkrfdPkKM L + 1), sr2lnkrfPhW L nc k

omit hk hL in
/-- **The budget `Z`** (= the `ZB` of the wrappers). -/
noncomputable def sr2lnkrfdPkZ (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lnkrfdPkZB L nc (sr2lnkrfdPkX L nc η N)

omit hk hL in
/-- The cells of the frame writer beyond `OUT + bnd + np`, without the word multiple. -/
noncomputable def sr2lnkrfdPkCells0 (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (N : ℕ) : ℕ :=
  5 * sr2lnkrfdPkZ L nc η N + sr2lnkrfdN2K nc om + sr2lnkreTbK L nc om (sr2lnkrfdPkX L nc η N) +
    sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N + sr2lnkrfPhS L nc 0 + sr2lnkrmM L.nb + 200

omit hk hL in
/-- **The cells of the `need`**: `need.cells ≥ sr2lnkrfdPkCells L nc om η N` (`N = ps[0]`). -/
noncomputable def sr2lnkrfdPkCells (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (N : ℕ) : ℕ :=
  sr2lnkrfdPkCells0 L nc om η N + 4000 * sr2lnkrfdPkZ L nc η N + sr2lnkrfdPkWM L nc

omit hk hL in
/-- The least `c`. -/
noncomputable def sr2lnkrfdPkC0 (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) : ℕ :=
  sr2lnkrfdPkPhB L nc + sr2lnkrfdPkD L nc om + 40

omit hk hL in
/-- The least `d`. -/
noncomputable def sr2lnkrfdPkD0 (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  16 * sr2lnkrfdPkKa L nc η

end PkM2D

/-- **Coverage** (pure arithmetic): the end of the frame is inside `OUT + bnd`. -/
theorem sr2lnkrfd_pk_cover {c d d0 numR numJ nPv X Sg D PhB lΦ : ℕ} (hX : 1 ≤ X) (hR : numR ≤ X)
    (hJ : numJ ≤ X) (hP : nPv ≤ X) (hl : lΦ ≤ PhB) (hXX : X * X ≤ Sg ^ d0) (hSg : 1 ≤ Sg)
    (hd : d0 ≤ d) (hc : PhB + D + 40 ≤ c) :
    12 + 3 * (numR * nPv) + numR * numJ + lΦ + 18 + D ≤ c * Sg ^ d := by
  have h1 : Sg ^ d0 ≤ Sg ^ d := Nat.pow_le_pow_right hSg hd
  have h2 : numR * nPv ≤ X * X := Nat.mul_le_mul hR hP
  have h3 : numR * numJ ≤ X * X := Nat.mul_le_mul hR hJ
  have h4 : 1 ≤ X * X := Nat.mul_pos hX hX
  have h5 : X * X ≤ Sg ^ d := hXX.trans h1
  have h6 : (PhB + D + 40) * (X * X) ≤ c * Sg ^ d := Nat.mul_le_mul hc h5
  nlinarith

section PkM2L

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

/-- `Kc ≤ nb B`. -/
theorem sr2lnkrfd_pk_Kc_le (hnc : 0 < nc) (hdom : S0.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    (sr2lnkreΓ hk hL nc om η N es).Kc ≤ sr2lnkrfdPkKM L :=
  sr2lnkw_Kc_le L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om
    (sr2lnks_group hL hnc hdom hLr).2.1

/-- The `Φ` word at the instance `Kc` is at most `sr2lnkrfdPkWM`. -/
theorem sr2lnkrfd_pk_PhW_le {Kc : ℕ} (h : Kc ≤ sr2lnkrfdPkKM L) :
    sr2lnkrfPhW L nc Kc ≤ sr2lnkrfdPkWM L nc :=
  Finset.single_le_sum (f := fun k => sr2lnkrfPhW L nc k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- `|Φ|` of the entry is at most `sr2lnkrfdPkPhB`. -/
theorem sr2lnkrfd_pk_Phi_le (hnc : 0 < nc) (hdom : S0.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnkreΓ hk hL nc om η N es).phis).length ≤ sr2lnkrfdPkPhB L nc := by
  rw [sr2itPhi_length]
  have hmem := sr2lnks_ent_mem (n := sr2lnkpN L nc) hL hnc hdom hLr
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := fun e : List IncFactor × ℕ => (sr2lnkfA e).prod * (sr2lnkfB e).prod * (sr2lnkfC e).prod) hmem)
  simpa [sr2lnkrfdPkPhB, sr2lnkfA, sr2lnkfB, sr2lnkfC, List.map_map, Function.comp_def] using this

end PkM2L

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lnkra_fr_done`, package time `T` (`ModSr2LayNestedKindRamFrDonePkC`)

Prefix `sr2lnkrfdPc`. Agent F2 (package time, need, cost, final theorem).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. gcongr lemmas for the time defs -/

@[gcongr] theorem sr2lnkrfdPc_ldT_gc {x y X Y : ℕ} (hx : x ≤ X) (hy : y ≤ Y) :
    sr2lnkrexmLdT x y ≤ sr2lnkrexmLdT X Y := sr2lnkrexm_ldT_mono hx hy

@[gcongr] theorem sr2lnkrfdPc_eTDL_gc {X X' P P' n len wm : ℕ} (hX : X ≤ X') (hP : P ≤ P') :
    sr2lnkrexeTDL X P n len wm ≤ sr2lnkrexeTDL X' P' n len wm := by
  unfold sr2lnkrexeTDL; gcongr

@[gcongr] theorem sr2lnkrfdPc_fdT_gc {X X' P P' n len wm : ℕ} (hX : X ≤ X') (hP : P ≤ P') :
    sr2lnkrtEdDwFdT X P n len wm ≤ sr2lnkrtEdDwFdT X' P' n len wm := by
  unfold sr2lnkrtEdDwFdT; gcongr



/-- `sr2lnkrfdMidTm` with the two logarithm times as free parameters. -/
noncomputable def sr2lnkrfdPcMidTm (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ)
    (ks : ℕ → ℕ) (X l1 l2 : ℕ) : ℕ :=
  sr2lnkrfdMidT (sr2lnkrfdUL L nc 2) (sr2lnkrfdDN L nc) (sr2lnkrfW12Tab L nc om)
    (sr2lnkrfW12Meta L nc) (t * (sr2lnkreΛ L).G * Kc) X
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod (sr2lnkreFV L nc).wl.length
    (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc)
    (sr2lnkrfdMcT (t * (sr2lnkreΛ L).G * Kc) (sr2lnkrfdFM L nc).wl.length
      (sr2lnkrfdFJ L nc).wl.length (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
      ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) t Kc ks).prod
      ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) t Kc ks).prod)
    (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFM L nc).nk)
      (sr2lnkrfdFM L nc).wl.length (sr2lnkrfdWm L nc))
    (sr2lnkrtEdSgPVT (t * (sr2lnkreΛ L).G * Kc * (sr2lnkrfdFJ L nc).nk)
      (sr2lnkrfdFJ L nc).wl.length (sr2lnkrfdWm L nc)) l1 l2

theorem sr2lnkrfdPc_midTm_eq (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ)
    (ks : ℕ → ℕ) (X numJ nP : ℕ) :
    sr2lnkrfdMidTm L nc om t Kc ks X numJ nP =
      sr2lnkrfdPcMidTm L nc om t Kc ks X (sr2lnkrexmLdT numJ nP)
        (sr2lnkrexmLdT (numJ / nP) ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) t Kc ks).prod) := rfl

theorem sr2lnkrfdPc_midTm_mono (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (t Kc : ℕ)
    (ks : ℕ → ℕ) {X X' l1 l1' l2 l2' : ℕ} (hX : X ≤ X') (h1 : l1 ≤ l1') (h2 : l2 ≤ l2') :
    sr2lnkrfdPcMidTm L nc om t Kc ks X l1 l2 ≤ sr2lnkrfdPcMidTm L nc om t Kc ks X' l1' l2' := by
  unfold sr2lnkrfdPcMidTm sr2lnkrfdMidT sr2lnkrfdKT sr2lnkrfWrBkT sr2lnkrfdMcT
    sr2lnkrexeTE sr2lnkrtEdSgPVT
  gcongr

/-! ## 2. The time pieces at `X` -/

section Pc

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The header time with the four log-size parameters `a = numR`, `b = nPv`, `c = numJ`,
`d = nP`, `q = numJ / nP` free. -/
noncomputable def sr2lnkrfdPcTH (a b c d q : ℕ) : ℕ :=
  sr2lnkrfdHeT (sr2lnkrfdIeT L nc)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 0).length)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 1).length)
    (sr2lnkrfdPrT (sr2lnksT L nc η N es) L.nb (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkrfdUL L nc 2).length)
    (sr2lnkrfdPvT (sr2lnkrfdFO L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkreFV L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkreFA L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFR L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFM L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrfdPvT (sr2lnkrfdFJ L nc) (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkrfdWm L nc))
    (sr2lnkrexmLdT a ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (sr2lnkrexmLdT b ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)
    (sr2lnkrexmLdT c d)
    (sr2lnkrexmLdT q ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)

/-- The class table time (`sr2lnkrfd_vC`). -/
noncomputable def sr2lnkrfdPcTC (X : ℕ) : ℕ :=
  sr2lnkrtEdStTgT (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
    (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
    ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 720

/-- The BIN time at `X`, `V`, `Dm`. -/
noncomputable def sr2lnkrfdPcTB (X V Dm : ℕ) : ℕ :=
  sr2lnkrfdBinTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
    (sr2lnkreΓ hk hL nc om η N es).ks X (sr2lnkrfdWm L nc) V
    ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) Dm (sr2lnkreTbR L nc)

/-- The ROW time at `X`. -/
noncomputable def sr2lnkrfdPcTR (X : ℕ) : ℕ :=
  sr2lnkrfdRowTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
    (sr2lnkreΓ hk hL nc om η N es).ks X

/-- The MID time at `X`: the two division logs at `X`. -/
noncomputable def sr2lnkrfdPcTM (X : ℕ) : ℕ :=
  sr2lnkrfdPcMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
    (sr2lnkreΓ hk hL nc om η N es).ks X (sr2lnkrexmLdT X X)
    (sr2lnkrexmLdT X ((sr2lnkrfdFJ L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)

/-- The `Φ` stage time. -/
noncomputable def sr2lnkrfdPcTΦ : ℕ :=
  sr2lnkrfPhT L nc (sr2lnkreΓ hk hL nc om η N es).Kc


/-- The row bound `N^{R + η}`. -/
noncomputable def sr2lnkrfdPcRb (S0 : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S0.st (es.map (srExchRate N))).R + η)

/-- The slot-row bound `N^{B − G + η}`. -/
noncomputable def sr2lnkrfdPcJb (S0 : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S0.st (es.map (srExchRate N))).B - (S0.st (es.map (srExchRate N))).G + η)

/-- **The package time.** -/
noncomputable def sr2lnkrfdPcT (S0 : Sr2NodeSpec) : ℕ :=
  sr2lnkrfWrDrBT (sr2lnkrfdPcRb S0 η N es) (sr2lnkrfdPcJb S0 η N es)
    ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
    (sr2lnkrfdPcTH hk hL nc om η N es (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N)
      (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N) (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdPcTC hk hL nc om η N es (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdPcTB hk hL nc om η N es (sr2lnkrfdPkX L nc η N) (2 ^ sr2lnkrfdWm L nc)
      (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdPcTR hk hL nc om η N es (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdPcTM hk hL nc om η N es (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdPcTΦ hk hL nc om η N es) + 200

theorem sr2lnkrfdPc_drBT_mono {n1 n1' n2 n2' n3 n3' a a' b b' c c' d d' e e' f f' : ℕ}
    (h1 : n1 ≤ n1') (h2 : n2 ≤ n2') (h3 : n3 ≤ n3') (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (hd : d ≤ d') (he : e ≤ e') (hf : f ≤ f') :
    sr2lnkrfWrDrBT n1 n2 n3 a b c d e f ≤ sr2lnkrfWrDrBT n1' n2' n3' a' b' c' d' e' f' := by
  unfold sr2lnkrfWrDrBT sr2lnkrfWrFlT
  gcongr

theorem sr2lnkrfdPcTH_le {a b c d q : ℕ} {X : ℕ} (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X) (hd : d ≤ X)
    (hq : q ≤ X) :
    sr2lnkrfdPcTH hk hL nc om η N es a b c d q ≤ sr2lnkrfdPcTH hk hL nc om η N es X X X X X := by
  unfold sr2lnkrfdPcTH sr2lnkrfdHeT
  gcongr




/-- The MID time of an instance (`numJ, nP ≤ X`, `X' ≤ X`) is below `PcTM X`. -/
theorem sr2lnkrfdPcTM_le {X X' numJ nP : ℕ} (hX : X' ≤ X) (hJ : numJ ≤ X) (hP : nP ≤ X) :
    sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks X' numJ nP ≤ sr2lnkrfdPcTM hk hL nc om η N es X := by
  rw [sr2lnkrfdPc_midTm_eq]
  exact sr2lnkrfdPc_midTm_mono L nc om _ _ _ hX (sr2lnkrexm_ldT_mono hJ hP)
    (sr2lnkrexm_ldT_mono ((Nat.div_le_self _ _).trans hJ) le_rfl)


end Pc

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package: the `meets` field (`ModSr2LayNestedKindRamFrDonePkM3`)

Prefix `sr2lnkrfd`. `sr2lnkrfd_pk_meets`: see the docstring of the theorem (and of `PkM1`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section PkM3

variable {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}

omit hk hL in
/-- **The helpers `H`** of the package. -/
noncomputable def sr2lnkrfdPkH (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (nl hb np : ℕ) :
    List Stmt :=
  sr2lnkrfdH L nc om nl hb (sr2lnkrmM L.nb) np (sr2lnkrfdEH L nc) (sr2lnkrfdEC L nc)
    (sr2lnkrfdEB L nc om) (sr2lnkrfdER L nc om) (sr2lnkrfdEM L nc om)

/-- **The entry time** at the instance sizes. -/
noncomputable def sr2lnkrfdPkTE (numR numJ nPv nP : ℕ) : ℕ :=
  sr2lnkrfWrDrBT numR numJ nPv
    (sr2lnkrfdPkTH hk hL nc om (η := η) (N := N) (es := es) numR nPv numJ nP)
    (sr2lnkrtEdStTgT (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
        (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) (sr2lnkrfdPkX L nc η N)
        ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
          (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 720)
    (sr2lnkrfdBinTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdPkX L nc η N) (sr2lnkrfdWm L nc)
      (2 ^ sr2lnkrfdWm L nc) ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (sr2lnkrfdPkX L nc η N)
      (sr2lnkreTbR L nc))
    (sr2lnkrfdRowTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdPkX L nc η N))
    (sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
      (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrfdPkX L nc η N) numJ nP)
    (sr2lnkrfPhT L nc (sr2lnkreΓ hk hL nc om η N es).Kc) + 200

set_option maxHeartbeats 64000000 in
/-- **The `meets` field of the wFrame package.**
Parameters: `T`, `need`, `N0` are arbitrary subject to
* `hN0 : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N0`;
* `hT`: for all `N ≥ N0`, `es` in the domain and sizes `numR numJ nPv nP ≤ sr2lnkrfdPkX L nc η N`,
  and `numR ≤ sr2lnkrfdPcRb`, `numJ ≤ sr2lnkrfdPcJb`, `nPv ≤ Γ.PA`,
  `sr2lnkrfdPkTE hk hL nc om numR numJ nPv nP ≤ T N es` (the entry time);
* `hneed`: for every `ps`, `sr2lnkrfdPkCells L nc om η (ps.getD 0 0) ≤ (need ps).cells` and `10 ≤ (need ps).depth`
  (`need.word` is not used).
Conclusion: the contract `Sr2lnkraFrC` at `np = sr2lnkrmNp L.nb nX` for `c ≥ sr2lnkrfdPkC0 L nc om`,
`d ≥ sr2lnkrfdPkD0 L nc η`, with body `sr2lnkrfdBody m hb` and helpers `sr2lnkrfdPkH`. -/
theorem sr2lnkrfd_pk_meets (hnc : 0 < nc) {m : ℕ} (har : Sr2Arity S0 m) (hη : 0 < η)
    {nX : ℕ} {ssX : List Sr2lvkdrLS} (hX : Sr2lnkrbXOk L.nb nX ssX)
    {Q : Program} {nl i hb : ℕ}
    (hAt : Sr2lnkraAt Q nl i hb (sr2lnkrfdBody m hb)
      (sr2lnkrfdPkH L nc om nl hb (sr2lnkrmNp L.nb nX)))
    {c d : ℕ} (hc : sr2lnkrfdPkC0 L nc om ≤ c) (hd : sr2lnkrfdPkD0 L nc η ≤ d)
    (T : ℕ → List ℕ → ℕ) (need : List ℕ → Need) (N0 : ℕ)
    (hN0 : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N0)
    (hT : ∀ (N : ℕ) (es : List ℕ) (numR numJ nPv nP : ℕ), N0 ≤ N → S0.dom (es.map (srExchRate N)) →
      numR ≤ sr2lnkrfdPkX L nc η N → numJ ≤ sr2lnkrfdPkX L nc η N → nPv ≤ sr2lnkrfdPkX L nc η N →
      nP ≤ sr2lnkrfdPkX L nc η N → numR ≤ sr2lnkrfdPcRb S0 η N es → numJ ≤ sr2lnkrfdPcJb S0 η N es →
      nPv ≤ (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) →
      sr2lnkrfdPkTE hk hL nc om (η := η) (N := N) (es := es) numR numJ nPv nP ≤ T N es)
    (hneed : ∀ ps : List ℕ, sr2lnkrfdPkCells L nc om η (ps.getD 0 0) ≤ (need ps).cells ∧
      10 ≤ (need ps).depth) :
    Sr2lnkraFrC S0 L hk hL nc om η Q i (sr2lnkrmNp L.nb nX) c d (sr2lnkraPar L nc η nX ssX) need T N0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hN hpre hpe hDg hFR hseg hOk
  have hN' : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N := hN0.trans hN
  have hdom := hpre.dom
  have hdom' : S0.dom (sr2lnksXs N es) := hdom
  have hLr := sr2lnkq_Lr hk hL nc hη.le hN'
  have hKc0 := sr2lnkre_Kc_pos hk hL nc hnc om hη.le hN' hdom
  have hPA1 := sr2lnkre_PA_pos hk hL nc om (η := η) (N := N) (es := es) (sr2lnksT L nc η N es)
  have hKcle := sr2lnkrfd_pk_Kc_le hk hL nc om hnc hdom' hLr
  have hPhi := sr2lnkrfd_pk_Phi_le hk hL nc om hnc hdom' hLr
  have hat := sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN' hdom
  have hks := (sr2lnks_group hL hnc hdom' hLr).2.1

  set X := sr2lnkrfdPkX L nc η N with hXdef
  set PA := (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) with hPAdef
  obtain ⟨nPv, hnPv⟩ : ∃ nPv, nPv = max nP PA := ⟨_, rfl⟩
  have sz := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le hN' hpre hnPv
  have hm : es.length = m := by simpa using har _ hdom
  obtain ⟨hOw, hOc, hOs, hOd⟩ := hOk
  obtain ⟨hCe, hDe⟩ := hneed (sr2lkrwPs N numR numI numJ w)
  have hps0 : (sr2lkrwPs N numR numI numJ w).getD 0 0 = N := rfl
  rw [hps0] at hCe
  simp only [sr2lnkrfdPkCells, sr2lnkrfdPkCells0] at hCe
  obtain ⟨bnd, hbnd⟩ : ∃ bnd, bnd = sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hbnd] at hseg hOc
  obtain ⟨np, hnp⟩ : ∃ np, np = sr2lnkrmNp L.nb nX := ⟨_, rfl⟩
  rw [← hnp] at hOc
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = sr2lnkrfdPkZ L nc η N := ⟨_, rfl⟩
  obtain ⟨WM, hWM⟩ : ∃ WM, WM = sr2lnkrfdPkWM L nc := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = sr2lnkrfdPkD L nc om := ⟨_, rfl⟩
  have hZs : sr2lnkrfdPkZ L nc η N = Z := hZ.symm
  have hWMs : sr2lnkrfdPkWM L nc = WM := hWM.symm
  rw [hZs, hWMs] at hCe
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 5 * Z + sr2lnkrfdN2K nc om +
      sr2lnkreTbK L nc om X + sr2lnkreTbW L nc om + 2 * X + sr2lnkrfPhS L nc 0 + sr2lnkrmM L.nb + 200 :=
    ⟨_, rfl⟩
  rw [← hC0] at hCe
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN'
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hN1)
  -- the layout
  obtain ⟨S, hS⟩ : ∃ S, S = OUT + bnd + np + C0 := ⟨_, rfl⟩
  obtain ⟨PCL, hPCL⟩ : ∃ PCL, PCL = OUT + 12 := ⟨_, rfl⟩
  obtain ⟨BIN, hBIN⟩ : ∃ BIN, BIN = PCL + numR * nPv := ⟨_, rfl⟩
  obtain ⟨ROW, hROW⟩ : ∃ ROW, ROW = BIN + numR * nPv := ⟨_, rfl⟩
  obtain ⟨MID, hMID⟩ : ∃ MID, MID = ROW + numR * nPv := ⟨_, rfl⟩
  obtain ⟨PHI, hPHI⟩ : ∃ PHI, PHI = MID + numR * numJ := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB, PB = PHI + 18 := ⟨_, rfl⟩
  obtain ⟨lΦ, hlΦ⟩ : ∃ lΦ, lΦ = (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
      (sr2lnkreΓ hk hL nc om η N es).phis).length := ⟨_, rfl⟩
  have hlΦB : lΦ ≤ sr2lnkrfdPkPhB L nc := hlΦ ▸ sr2lnkrfd_pk_Phi_le hk hL nc om hnc hdom' hLr
  have hXX : X * X ≤ (N + numR + numI + numJ + 2 ^ w + 1) ^ sr2lnkrfdPkD0 L nc η := by
    have e : X * X = N ^ sr2lnkrfdPkD0 L nc η := by
      simp only [hXdef, sr2lnkrfdPkX, sr2lnkrfdPkD0]; rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e]; exact Nat.pow_le_pow_left (show N ≤ N + numR + numI + numJ + 2 ^ w + 1 by linarith [Nat.zero_le numR, Nat.zero_le numI, Nat.zero_le numJ, Nat.zero_le (2 ^ w)]) _
  have hcov := sr2lnkrfd_pk_cover (c := c) (d := d) (numR := numR) (numJ := numJ) (nPv := nPv)
    (D := D) (PhB := sr2lnkrfdPkPhB L nc) hX1 sz.hR sz.hJ sz.hPv hlΦB hXX (Nat.le_add_left 1 _) hd
    (by rw [hD]; exact hc)
  have hbnd' : bnd = c * (N + numR + numI + numJ + 2 ^ w + 1) ^ d := by
    rw [hbnd]; rfl
  rw [← hbnd'] at hcov
  have hPHI12 : PHI = OUT + 12 + 3 * (numR * nPv) + numR * numJ := by
    rw [hPHI, hMID, hROW, hBIN, hPCL]; ring
  have hcov' : PHI + lΦ + 18 + D ≤ OUT + bnd := by omega
  have hSl : S + 4000 * Z + WM ≤ lim.space := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = OUT + bnd := ⟨_, rfl⟩
  rw [← hP] at hseg hOc
  have hPDP : PB + D ≤ P := by omega
  have hnp' : sr2lnkrmM L.nb + 32 + L.nb ≤ np := by
    rw [hnp]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
  have hAt' : Sr2lnkraAt Q nl i hb (sr2lnkrfdBody m hb)
      (sr2lnkrfdH L nc om nl hb (sr2lnkrmM L.nb) np (sr2lnkrfdEH L nc) (sr2lnkrfdEC L nc)
        (sr2lnkrfdEB L nc om) (sr2lnkrfdER L nc om) (sr2lnkrfdEM L nc om)) := by
    rw [hnp]; exact hAt
  obtain ⟨hDr, qH, qC, qB, qR, qM, eqH, eqC, eqB, eqR, eqM, hLib, hdv, hpow, hlog, hpbody⟩ :=
    sr2lnkrfd_at hAt'
  have hnP : 0 < nP := hpre.pool.2.2.2.1
  have hPO : POOL + numJ ≤ OUT := hpre.pool_below
  obtain ⟨aOf, haOf⟩ : ∃ aOf : ℕ → ℕ, ∀ j : Fin numJ, aOf j = (π j).val :=
    ⟨fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0, fun j => by simp [j.isLt]⟩
  have hPool : ∀ j < numJ, μ (POOL + j) = (aOf j : ℤ) := fun j hj => by
    rw [haOf ⟨j, hj⟩]; exact hpre.pool.1 ⟨j, hj⟩
  have haX : ∀ j < numJ, aOf j ≤ X := fun j hj => by
    rw [haOf ⟨j, hj⟩]; exact (π ⟨j, hj⟩).isLt.le.trans sz.hP
  have hPA3 : μ (P + 3) = (PA : ℤ) := by
    have := sr2lnkrfd_pa hk hL nc om hη hX hdom (P := P) (ν := μ) hseg
    exact this
  have hnd : (sr2lnkraFam S0 L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd =
      (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) *
        ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) +
          (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)) := rfl
  have hZsz : sr2lnkrfdNmZo hk hL nc om η N es X ≤ Z := by rw [hZ]; exact sz.hZ
  have hSZ : P + 5 * Z + sr2lnkrfdN2K nc om ≤ S := by omega
  have hW : ((S + 4000 * Z : ℕ) : ℤ) ≤ lim.word := by
    have : S + 4000 * Z ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hOs
  have hSW : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ lim.space)) hOs
  have hFRS : FR < S := by omega
  have hh3 : 3 < (sr2lnkraPar L nc η nX ssX N es).length := by
    show 3 < (sr2lnkrfPar L nc η nX ssX N es).length
    rw [sr2lnkrfPar_length]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; have := hL.nb_pos; omega
  have hFV : ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod ≤ X :=
    hat.fV.trans (Nat.le_self_pow (by norm_num) _)
  have hXAs := sz.hXA
  have hV : ∀ μ1 : ℕ → ℤ, Sr2lnkrfdMF μ1 PHI P FR POOL nP numJ numR nPv OUT
        (sr2lnkraPar L nc η nX ssX N es) →
      (∀ a < OUT, μ1 a = μ a) → (∀ a, PB + D ≤ a → μ1 a = μ a) →
      Sr2lnkrfWrDrV lim.word S OUT PHI PB D μ1 (sr2lnkrfdEH L nc) 1 12
        (fun _ l₂ => sr2lnkrfdHvI hk hL nc om (η := η) (N := N) (es := es)
          (sr2lnkrfdIeV hk hL nc om (η := η) (N := N) (es := es)) OUT numR numJ nPv nP l₂)
        (sr2lnkrfdPkTH hk hL nc om (η := η) (N := N) (es := es) numR nPv numJ nP) ∧
      Sr2lnkrfWrDrV lim.word S OUT PHI PB D μ1 (sr2lnkrfdEC L nc) numR nPv
        (fun v a => (sr2lnkreΓ hk hL nc om η N es).tag (sr2lnksT L nc η N es) a +
          (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * v)
        (sr2lnkrtEdStTgT (sr2lnksT L nc η N es * L.nb * (sr2lnkreΓ hk hL nc om η N es).Kc * 5)
          (sr2lnkreFA L nc).wl.length (sr2lnkrfdWm L nc) X
          ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
            (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod + 720) ∧
      Sr2lnkrfWrDrV lim.word S OUT PHI PB D μ1 (sr2lnkrfdEB L nc om) numR nPv
        (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 0)
          (sr2lnksT L nc η N es)
          ((sr2lnkreΓ hk hL nc om η N es).outerN ((sr2lnkreZ hk hL nc om η N es).fp
            (sr2lnksT L nc η N es) φ) (sr2lnksT L nc η N es) numR v a)
          (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 0 (sr2lnksT L nc η N es) v a))
        (sr2lnkrfdBinTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkreΓ hk hL nc om η N es).ks X (sr2lnkrfdWm L nc) (2 ^ sr2lnkrfdWm L nc) PA
          ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
          ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
          ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) X (sr2lnkreTbR L nc)) ∧
      Sr2lnkrfWrDrV lim.word S OUT PHI PB D μ1 (sr2lnkrfdER L nc om) numR nPv
        (fun v a => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 1)
          (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).rpreN (sr2lnksT L nc η N es) v a)
          (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 1 (sr2lnksT L nc η N es) v a))
        (sr2lnkrfdRowTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkreΓ hk hL nc om η N es).ks X) ∧
      Sr2lnkrfWrDrV lim.word S OUT PHI PB D μ1 (sr2lnkrfdEM L nc om) numR numJ
        (fun v j => sr2lnkfEnc (sr2lnkrfdBs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) 2)
          (sr2lnksT L nc η N es) ((sr2lnkreΓ hk hL nc om η N es).mpreN (sr2lnksT L nc η N es) (j / nP)
            (aOf j)) (sr2lnkrfdGd (sr2lnkreΓ hk hL nc om η N es) 2 (sr2lnksT L nc η N es) v (aOf j)))
        (sr2lnkrfdMidTm L nc om (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
          (sr2lnkreΓ hk hL nc om η N es).ks X numJ nP) := by
    intro μ1 hMF h1 h2
    have hDg1 : Sr2lcDigitsAt μ1 FR (sr2lcDigits φ) := fun s hs => by
      have hl : (sr2lcDigits φ).length =
          (sr2lnkraFam S0 L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd := by simp [sr2lcDigits]
      rw [h1 (FR + s) (by omega)]; exact hDg s hs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact sr2lnkrfd_pk_vH hk hL nc om hη hX hdom hMF (by omega) hPDP hZsz hSZ hW (by omega) (by omega)
        hFRS (by omega) sz.hJ sz.hR sz.hPv sz.hP hnP sz.hpA (sz.hB2 _ _) (sz.hB3 _ _) (sz.hB4 _ _)
        (fun j => by
          rw [sr2lnks_geo_ks]; unfold sr2lnklmKs
          split_ifs with h
          · exact lt_of_le_of_lt (hks ⟨j, h⟩) Nat.lt_two_pow_self
          · exact Nat.two_pow_pos _) hKc0
    · exact sr2lnkrfd_pk_vC hk hL nc om hη hX hdom hMF (by omega) hPDP hZsz hSZ hW (by omega) (by omega)
        hFRS sz.hPv sz.hR sz.hPA hKc0
    · exact sr2lnkrfd_pk_vB hk hL nc om hη hX hdom rfl rfl rfl rfl rfl rfl rfl rfl φ hMF hDg1 (by omega) hPDP
        hZsz hSZ hW (by rw [← hnd]; omega) (by omega) (by omega) sz.hrad sz.hR sz.hPv sz.hpA sz.hXA sz.hXT
        sz.hXF (by omega) sz.hwm sz.hOut sz.hBin hFRS hKc0 hPA1
    · exact sr2lnkrfd_pk_vR hk hL nc om hη hX hdom hMF (by omega) hPDP hZsz hSZ hW hFRS sz.hR sz.hPv sz.hRow hKc0
    · exact sr2lnkrfd_pk_vM hk hL nc om hη hX hdom hMF (by omega) hPDP hZsz hSZ hW hFRS sz.hR hnP hPO
        (by omega) (fun j hj => by rw [h1 (POOL + j) (by omega)]; exact hPool j hj) sz.hJ sz.hP haX sz.hMid
        sz.hMidB hKc0
  have hKcM := sr2lnkrfd_pk_PhW_le (nc := nc) hKcle
  have hPhS : sr2lnkrfPhS L nc (sr2lnkreΓ hk hL nc om η N es).Kc = sr2lnkrfPhS L nc 0 := rfl
  have hΦ : ∀ μ1 : ℕ → ℤ, Sr2lnkrfdMF μ1 PHI P FR POOL nP numJ numR nPv OUT
        (sr2lnkraPar L nc η nX ssX N es) →
      (∀ a < OUT, μ1 a = μ a) → (∀ a, PB + D ≤ a → μ1 a = μ a) →
      ∀ ν : ℕ → ℤ, (∀ a, PB + D ≤ a → ν a = μ1 a) →
      Meets { lim with space := S } Q (hb + 16) (dp + 1 + 1)
        [((P + sr2lnkrmM L.nb + 32 : ℕ) : ℤ), (PHI : ℤ), ((P + np : ℕ) : ℤ)] ν
        (sr2lnkrfPhT L nc (sr2lnkreΓ hk hL nc om η N es).Kc)
        fun r ν' => r = (lΦ : ℤ) ∧ Seg ν' PHI (sr2itPhi (sr2lnkfUs (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkreΓ hk hL nc om η N es).phis) ∧ ∀ x < PHI, ν' x = ν x := by
    intro μ1 hMF h1 h2 ν hν
    have := sr2lnkrfd_hPhi hk hL nc om hη hX hdom (lim := { lim with space := S }) (Q := Q) (hb := hb)
      (nl := nl) (dp := dp) (mo := sr2lnkrmM L.nb) (np := np) hLib hdv hMF hν hPDP rfl hnp'
      (by rw [← hlΦ]; omega) (by show P + np + sr2lnkrfPhS L nc _ ≤ S; omega)
      (by
        show (((sr2lnkrfPhW L nc (sr2lnkreΓ hk hL nc om η N es).Kc + S : ℕ)) : ℤ) ≤ lim.word
        have : sr2lnkrfPhW L nc (sr2lnkreΓ hk hL nc om η N es).Kc + S ≤ lim.space := by omega
        exact le_trans (by exact_mod_cast this) hOs)
      (by show dp + 2 + 2 < lim.depth; omega)
    rw [hlΦ]; exact this
  have hent := sr2lnkrfd_entry (lim := { lim with space := S }) (Q := Q) (i := i) (hb := hb) (nl := nl)
    (m := m) (dp := dp) (mo := sr2lnkrmM L.nb) (np := np) (SLOTS := SLOTS) (N := N) hpbody hDr qH qC qB qR qM eqH eqC eqB eqR eqM
    hdv hpow hlog csr es hm hseg hPA3 hnPv hh3 hPCL hBIN hROW hMID hPHI hPB hPDP
    (by show P + sr2lnkrmM L.nb + 32 + np ≤ S; omega) (by show PHI + lΦ ≤ S; omega)
    (by rw [hD]; unfold sr2lnkrfdPkD; omega) (by rw [hD]; unfold sr2lnkrfdPkD; omega)
    (by rw [hD]; unfold sr2lnkrfdPkD; omega) (by rw [hD]; unfold sr2lnkrfdPkD; omega)
    (by rw [hD]; unfold sr2lnkrfdPkD; omega) hSW (by show dp + 1 + 2 < lim.depth; omega)
    hV hΦ
  have hTle := hT N es numR numJ nPv nP hN hdom sz.hR sz.hJ sz.hPv sz.hP hpre.size.1
    hpre.size.2.2.1 (by
      have h := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hdom' hLr om
        hpre.pool.2.2.2.2.2.1
      rw [hnPv]; exact max_le (le_of_lt h) le_rfl)
  obtain ⟨body, hb', σ', cc, he, hc', hR', -⟩ :=
    APSPResearch.Frontier.Meets.space_frame (by omega : S ≤ lim.space) hent
  obtain ⟨hres, htabs, hseg', hlt⟩ := hR'
  have hPe : P = OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by rw [hP, hbnd]
  rw [hPe] at he
  refine ⟨body, hb', σ', cc, he, hc'.trans hTle, PHI + lΦ, hres, by omega, by omega, ?_, hlt⟩
  exact sr2lnkrfd_frameLoc hk hL nc om (η := η) (N := N) (es := es) (numR := numR) (numJ := numJ)
    (nP := nP) (nPv := nPv) (OUT := OUT) (PCL := PCL) (BIN := BIN) (ROW := ROW) (MID := MID)
    (PHI := PHI) (END := PHI + lΦ) π φ (by rw [hnPv]; rfl)
    (sr2lnkrfd_hie hk hL nc om hnc hdom' hLr) aOf haOf htabs hPCL hBIN hROW hMID hPHI
    hseg' (by rw [hlΦ]; exact le_of_eq rfl)


end PkM3

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# `sr2lnkra_fr_done`, package need (`ModSr2LayNestedKindRamFrDonePkC3`)

Prefix `sr2lnkrfdPc`. `sr2lnkrfdPcNeed L nc om η ps = ⟨0, sr2lnkrfdPkCells L nc om η (ps.getD 0 0), 10⟩`
(F1's `sr2lnkrfdPkCells`), and `PolyNeedN` of it.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **The need** of the frame package. -/
noncomputable def sr2lnkrfdPcNeed (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, sr2lnkrfdPkCells L nc om η (ps.getD 0 0), 10⟩

/-- `TbK` is at most linear in `Dm`. -/
theorem sr2lnkrfdPc_tbK_le (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (Dm : ℕ) :
    sr2lnkreTbK L nc om Dm ≤ (Dm + 1) * sr2lnkreTbK L nc om 0 := by
  unfold sr2lnkreTbK
  rw [mul_add, mul_add, mul_add, Finset.mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (Finset.sum_le_sum fun j _ => ?_)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · exact Nat.le_mul_of_pos_left _ (by omega)
  · nlinarith [Nat.zero_le Dm, Nat.zero_le (sr2lnkrfTR L nc (j / 6) (j % 6)),
      Nat.zero_le (sr2lnkrfTOff L nc (j / 6) (j % 6)), Nat.zero_le j,
      Nat.zero_le (sr2lnkrfTR L nc (j / 6) (j % 6) * 2 ^ sr2lnkrfTW L nc (j / 6) (j % 6)),
      Nat.zero_le (sr2lnkreTbW L nc om)]

theorem sr2lnkrfdPc_need_poly (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) :
    PolyNeedN (sr2lnkrfdPcNeed L nc om η) := by
  set c := sr2lnkrfdNmCst L nc + 2 * L.nb + 30 with hc
  set K := sr2lnkrfdPkKa L nc η with hK
  set C0 := 5 * c + 4000 * c + sr2lnkrfdN2K nc om + 2 * sr2lnkreTbK L nc om 0 +
    sr2lnkreTbW L nc om + 2 + sr2lnkrfPhS L nc 0 + sr2lnkrmM L.nb + 200 +
    sr2lnkrfdPkWM L nc + 10 with hC0
  refine ⟨C0, 16 * K, fun ps => ?_⟩
  have hhead : (ps.getD 0 0) + 1 ≤ (ps.map (· + 1)).prod := by
    rcases ps with _ | ⟨p, rest⟩
    · simp
    · simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
      have : 1 ≤ (rest.map (· + 1)).prod := by
        apply List.one_le_prod_of_one_le; intro x hx; simp at hx; omega
      nlinarith
  set N := ps.getD 0 0 with hN
  set Pr := (ps.map (· + 1)).prod with hPr
  have hPr1 : 1 ≤ Pr := by omega
  have hX : sr2lnkrfdPkX L nc η N ≤ (N + 1) ^ (8 * K) := by
    unfold sr2lnkrfdPkX
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_left (Nat.le_succ N) _
  have hY1 : 1 ≤ (N + 1) ^ (8 * K) := Nat.one_le_pow _ _ (by omega)
  have hQ : (N + 1) ^ (8 * K) * (N + 1) ^ (8 * K) ≤ Pr ^ (16 * K) := by
    calc _ = (N + 1) ^ (16 * K) := by rw [← pow_add]; congr 1; omega
      _ ≤ Pr ^ (16 * K) := Nat.pow_le_pow_left hhead _
  have hQ1 : 1 ≤ Pr ^ (16 * K) := Nat.one_le_pow _ _ hPr1
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (N + 1) ^ (8 * K) := ⟨_, rfl⟩
  rw [← hYd] at hX hY1 hQ
  obtain ⟨X, hXd⟩ : ∃ X, X = sr2lnkrfdPkX L nc η N := ⟨_, rfl⟩
  rw [← hXd] at hX
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = Pr ^ (16 * K) := ⟨_, rfl⟩
  rw [← hQd] at hQ hQ1
  have hXQ : X ≤ Q := by nlinarith
  have hXXQ : X * X ≤ Q := by nlinarith
  have hTb := sr2lnkrfdPc_tbK_le L nc om X
  have hTb' : sr2lnkreTbK L nc om X ≤ 2 * sr2lnkreTbK L nc om 0 * Q := by
    calc _ ≤ (X + 1) * sr2lnkreTbK L nc om 0 := hTb
      _ ≤ (2 * Q) * sr2lnkreTbK L nc om 0 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hZ : sr2lnkrfdPkZ L nc η N ≤ c * Q := by
    unfold sr2lnkrfdPkZ sr2lnkrfdPkZB
    rw [← hXd]
    exact Nat.mul_le_mul_left _ hXXQ
  unfold polyBound sr2lnkrfdPcNeed
  simp only
  rw [← hN, ← hPr, ← hQd]
  have hcells : sr2lnkrfdPkCells L nc om η N ≤ (C0 - 10) * Q := by
    unfold sr2lnkrfdPkCells sr2lnkrfdPkCells0
    rw [← hXd] at *
    have hW : sr2lnkrfdPkWM L nc ≤ sr2lnkrfdPkWM L nc * Q := Nat.le_mul_of_pos_right _ hQ1
    have e1 : sr2lnkrfdN2K nc om ≤ sr2lnkrfdN2K nc om * Q := Nat.le_mul_of_pos_right _ hQ1
    have e2 : sr2lnkreTbW L nc om ≤ sr2lnkreTbW L nc om * Q := Nat.le_mul_of_pos_right _ hQ1
    have e3 : sr2lnkrfPhS L nc 0 ≤ sr2lnkrfPhS L nc 0 * Q := Nat.le_mul_of_pos_right _ hQ1
    have e4 : sr2lnkrmM L.nb ≤ sr2lnkrmM L.nb * Q := Nat.le_mul_of_pos_right _ hQ1
    have e5 : 200 ≤ 200 * Q := Nat.le_mul_of_pos_right _ hQ1
    have e6 : 2 * X ≤ 2 * Q := by omega
    have e7 : 2 ≤ 2 * Q := by omega
    have : C0 - 10 = 5 * c + 4000 * c + sr2lnkrfdN2K nc om + 2 * sr2lnkreTbK L nc om 0 +
      sr2lnkreTbW L nc om + 2 + sr2lnkrfPhS L nc 0 + sr2lnkrmM L.nb + 200 +
      sr2lnkrfdPkWM L nc := by omega
    rw [this]
    nlinarith
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · calc _ ≤ (C0 - 10) * Q := hcells
      _ ≤ 2 ^ C0 * Q := Nat.mul_le_mul_right _ (by
          have := @Nat.lt_two_pow_self C0; omega)
  · calc 10 ≤ 10 * Q := Nat.le_mul_of_pos_right _ hQ1
      _ ≤ 2 ^ C0 * Q := Nat.mul_le_mul_right _ (by
          have := @Nat.lt_two_pow_self C0; omega)

end APSPResearch.Modular.SharedRows

end
end

section


@[expose] public section

/-!
# Kind RAM library, frame writer: header and tables of any frame (`ModSr2LayAffineKindRamFrW`)

Family-agnostic (prefix `sr2lkrfw`). `sr2lkrfwBody iC` (`iC` = the copy procedure
`sr2lkrfcBody`), args
`[ie, t, nBin, nRow, nMid, nCls, nOut, numR, nP, numJ, BINI, ROWI, MIDI, PCLI, PHII, lenΦ, OUT]`,
copies the precomputed tables of a frame `F : Sr2lcFrame numR numJ nP` (`BINI[v·nP + a] = bin`,
`ROWI`, `PCLI` likewise, `MIDI[v·numJ + j] = mid`, `Φ` at `PHII`) to the layout

    OUT .. OUT+11   header [ie, t, nBin, nRow, nMid, BIN, ROW, MID, PHI, nCls, PCL, nOut]
    BIN = OUT + 12, ROW = BIN + numR·nP, MID = ROW + numR·nP, PCL = MID + numR·numJ,
    PHI = PCL + numR·nP, END = PHI + |Φ|

and returns `END` (`sr2lkrfw_meets`: `Sr2lcFrameLoc μ' OUT END menu F`, memory outside
`[OUT, END)` kept). The inputs must lie outside `[OUT, END)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The frame writer. Locals: `0..16` args, `17 nPt, 18 nDn, 19 BIN, 20 ROW, 21 MID, 22 PCL,
23 PHI, 24 scratch`. -/
def sr2lkrfwBody (iC : ℕ) : Stmt :=
  .set 17 (v 7 *' v 8) ;; .set 18 (v 7 *' v 9) ;; .set 19 (v 16 +' k 12) ;;
  .set 20 (v 19 +' v 17) ;; .set 21 (v 20 +' v 17) ;; .set 22 (v 21 +' v 18) ;;
  .set 23 (v 22 +' v 17) ;;
  .call iC [v 17, v 10, v 19] 24 ;; .call iC [v 17, v 11, v 20] 24 ;;
  .call iC [v 18, v 12, v 21] 24 ;; .call iC [v 17, v 13, v 22] 24 ;;
  .call iC [v 15, v 14, v 23] 24 ;;
  .store (v 16) (v 0) ;; .store (v 16 +' k 1) (v 1) ;; .store (v 16 +' k 2) (v 2) ;;
  .store (v 16 +' k 3) (v 3) ;; .store (v 16 +' k 4) (v 4) ;; .store (v 16 +' k 5) (v 19) ;;
  .store (v 16 +' k 6) (v 20) ;; .store (v 16 +' k 7) (v 21) ;; .store (v 16 +' k 8) (v 23) ;;
  .store (v 16 +' k 9) (v 5) ;; .store (v 16 +' k 10) (v 22) ;; .store (v 16 +' k 11) (v 6) ;;
  .set 0 (v 23 +' v 15)

/-- Time of the frame writer. -/
def sr2lkrfwT (nPt nDn lenΦ : ℕ) : ℕ := 17 * (3 * nPt + nDn + lenΦ) + 200

/-- The end of the frame written at `OUT`. -/
def sr2lkrfwEnd (OUT numR numJ nP lenΦ : ℕ) : ℕ :=
  OUT + 12 + 3 * (numR * nP) + numR * numJ + lenΦ

theorem sr2lkrfw_idx {n m : ℕ} (v : Fin n) (a : Fin m) : v.val * m + a.val < n * m := by
  have h1 := v.isLt; have h2 := a.isLt
  calc v.val * m + a.val < v.val * m + m := by omega
    _ = (v.val + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right _ h1

set_option maxHeartbeats 8000000 in
/-- **The frame writer meets** its contract. -/
theorem sr2lkrfw_meets {lim : Limits} {P : Program} {p iC d : ℕ}
    (hp : P[p]? = some (sr2lkrfwBody iC)) (hC : P[iC]? = some sr2lkrfcBody)
    {μ : ℕ → ℤ} {numR numJ nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {F : Sr2lcFrame numR numJ nP} {ie BINI ROWI MIDI PCLI PHII OUT : ℕ}
    (hie : menu[ie]? = some F.ent)
    (hbin : ∀ (v : Fin numR) (a : Fin nP), μ (BINI + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ))
    (hrow : ∀ (v : Fin numR) (a : Fin nP), μ (ROWI + v.val * nP + a.val) = ((F.row (v, a)).val : ℤ))
    (hpcl : ∀ (v : Fin numR) (a : Fin nP), μ (PCLI + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ))
    (hmid : ∀ (v : Fin numR) (j : Fin numJ),
      μ (MIDI + v.val * numJ + j.val) = ((F.mid v j).val : ℤ))
    (hphi : Seg μ PHII F.Φ)
    (hend : sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth)
    (h1 : BINI + numR * nP ≤ lim.space) (h2 : ROWI + numR * nP ≤ lim.space)
    (h3 : MIDI + numR * numJ ≤ lim.space) (h4 : PCLI + numR * nP ≤ lim.space)
    (h5 : PHII + F.Φ.length ≤ lim.space)
    (g1 : BINI + numR * nP ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ BINI)
    (g2 : ROWI + numR * nP ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ ROWI)
    (g3 : MIDI + numR * numJ ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ MIDI)
    (g4 : PCLI + numR * nP ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ PCLI)
    (g5 : PHII + F.Φ.length ≤ OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ PHII) :
    Meets lim P p d [(ie : ℤ), (F.t : ℤ), (F.nBin : ℤ), (F.nRow : ℤ), (F.nMid : ℤ), (F.nCls : ℤ),
        (F.nOut : ℤ), (numR : ℤ), (nP : ℤ), (numJ : ℤ), (BINI : ℤ), (ROWI : ℤ), (MIDI : ℤ),
        (PCLI : ℤ), (PHII : ℤ), (F.Φ.length : ℤ), (OUT : ℤ)] μ
      (sr2lkrfwT (numR * nP) (numR * numJ) F.Φ.length)
      (fun res μ' => res = (sr2lkrfwEnd OUT numR numJ nP F.Φ.length : ℤ) ∧
        Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP F.Φ.length) menu F ∧
        ∀ a, (a < OUT ∨ sr2lkrfwEnd OUT numR numJ nP F.Φ.length ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lkrfwBody sr2lkrfwT
  have hPt : ((numR : ℤ) * (nP : ℤ)) = ((numR * nP : ℕ) : ℤ) := by push_cast; ring
  have hDn : ((numR : ℤ) * (numJ : ℤ)) = ((numR * numJ : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨nPt, hnPt⟩ : ∃ x, numR * nP = x := ⟨_, rfl⟩
  obtain ⟨nDn, hnDn⟩ : ∃ x, numR * numJ = x := ⟨_, rfl⟩
  obtain ⟨lΦ, hlΦ⟩ : ∃ x, F.Φ.length = x := ⟨_, rfl⟩
  have hidxP : ∀ (v : Fin numR) (a : Fin nP), v.val * nP + a.val < nPt := fun v a =>
    hnPt ▸ sr2lkrfw_idx v a
  have hidxJ : ∀ (v : Fin numR) (j : Fin numJ), v.val * numJ + j.val < nDn := fun v j =>
    hnDn ▸ sr2lkrfw_idx v j
  unfold sr2lkrfwEnd at hend g1 g2 g3 g4 g5 ⊢
  rw [hnPt] at hPt h1 h2 h4 g1 g2 g3 g4 g5 hend ⊢
  rw [hnDn] at hDn h3 g1 g2 g3 g4 g5 hend ⊢
  rw [hlΦ] at h5 g1 g2 g3 g4 g5 hend ⊢
  have tq1 : sr2lkrfcT nPt = 17 * nPt + 6 := rfl
  have tq2 : sr2lkrfcT nDn = 17 * nDn + 6 := rfl
  have tq3 : sr2lkrfcT lΦ = 17 * lΦ + 6 := rfl
  ram_light_begin
  ram_light_set ((nPt : ℕ) : ℤ) using hPt
  ram_light_set ((nDn : ℕ) : ℤ) using hDn
  ram_light_set ((OUT + 12 : ℕ) : ℤ)
  ram_light_set ((OUT + 12 + nPt : ℕ) : ℤ)
  ram_light_set ((OUT + 12 + nPt + nPt : ℕ) : ℤ)
  ram_light_set ((OUT + 12 + nPt + nPt + nDn : ℕ) : ℤ)
  ram_light_set ((OUT + 12 + nPt + nPt + nDn + nPt : ℕ) : ℤ)
  ram_light_call (sr2lkrfc_meets (lim := lim) (d := d + 1) (μ := μ) (n := nPt) (SRC := BINI)
    (DST := OUT + 12) hC (by omega) (by omega) hsw (by omega)) using sr2lkrfcT with r1 μ1 ⟨c1, k1⟩
  ram_light_call (sr2lkrfc_meets (lim := lim) (d := d + 1) (μ := μ1) (n := nPt) (SRC := ROWI)
    (DST := OUT + 12 + nPt) hC (by omega) (by omega) hsw (by omega)) using sr2lkrfcT with r2 μ2 ⟨c2, k2⟩
  ram_light_call (sr2lkrfc_meets (lim := lim) (d := d + 1) (μ := μ2) (n := nDn) (SRC := MIDI)
    (DST := OUT + 12 + nPt + nPt) hC (by omega) (by omega) hsw (by omega)) using sr2lkrfcT with r3 μ3 ⟨c3, k3⟩
  ram_light_call (sr2lkrfc_meets (lim := lim) (d := d + 1) (μ := μ3) (n := nPt) (SRC := PCLI)
    (DST := OUT + 12 + nPt + nPt + nDn) hC (by omega) (by omega) hsw (by omega))
    using sr2lkrfcT with r4 μ4 ⟨c4, k4⟩
  ram_light_call (sr2lkrfc_meets (lim := lim) (d := d + 1) (μ := μ4) (n := lΦ) (SRC := PHII)
    (DST := OUT + 12 + nPt + nPt + nDn + nPt) hC (by omega) (by omega) hsw (by omega))
    using sr2lkrfcT with r5 μ5 ⟨c5, k5⟩
  ram_light_store OUT (ie : ℤ)
  ram_light_store (OUT + 1) (F.t : ℤ)
  ram_light_store (OUT + 2) (F.nBin : ℤ)
  ram_light_store (OUT + 3) (F.nRow : ℤ)
  ram_light_store (OUT + 4) (F.nMid : ℤ)
  ram_light_store (OUT + 5) ((OUT + 12 : ℕ) : ℤ)
  ram_light_store (OUT + 6) ((OUT + 12 + nPt : ℕ) : ℤ)
  ram_light_store (OUT + 7) ((OUT + 12 + nPt + nPt : ℕ) : ℤ)
  ram_light_store (OUT + 8) ((OUT + 12 + nPt + nPt + nDn + nPt : ℕ) : ℤ)
  ram_light_store (OUT + 9) (F.nCls : ℤ)
  ram_light_store (OUT + 10) ((OUT + 12 + nPt + nPt + nDn : ℕ) : ℤ)
  ram_light_store (OUT + 11) (F.nOut : ℤ)
  ram_light_set ((OUT + 12 + nPt + nPt + nDn + nPt + lΦ : ℕ) : ℤ)
  have back : ∀ a, (a < OUT + 12 ∨ OUT + 12 + 3 * nPt + nDn + lΦ ≤ a) → μ5 a = μ a :=
    fun a ha => by
      rw [k5 a (by omega), k4 a (by omega), k3 a (by omega), k2 a (by omega), k1 a (by omega)]
  have tB : ∀ i < nPt, μ5 (OUT + 12 + i) = μ (BINI + i) := fun i hi => by
    rw [k5 _ (by omega), k4 _ (by omega), k3 _ (by omega), k2 _ (by omega), c1 i hi]
  have tR : ∀ i < nPt, μ5 (OUT + 12 + nPt + i) = μ (ROWI + i) := fun i hi => by
    rw [k5 _ (by omega), k4 _ (by omega), k3 _ (by omega), c2 i hi, k1 _ (by omega)]
  have tM : ∀ i < nDn, μ5 (OUT + 12 + nPt + nPt + i) = μ (MIDI + i) := fun i hi => by
    rw [k5 _ (by omega), k4 _ (by omega), c3 i hi, k2 _ (by omega), k1 _ (by omega)]
  have tC : ∀ i < nPt, μ5 (OUT + 12 + nPt + nPt + nDn + i) = μ (PCLI + i) := fun i hi => by
    rw [k5 _ (by omega), c4 i hi, k3 _ (by omega), k2 _ (by omega), k1 _ (by omega)]
  have tP : ∀ i < lΦ, μ5 (OUT + 12 + nPt + nPt + nDn + nPt + i) = μ (PHII + i) := fun i hi => by
    rw [c5 i hi, k4 _ (by omega), k3 _ (by omega), k2 _ (by omega), k1 _ (by omega)]
  refine ⟨by simp; omega, fun μ'' hag => ?_, fun a ha => ?_⟩
  · refine ⟨ie, OUT + 12, OUT + 12 + nPt, OUT + 12 + nPt + nPt, OUT + 12 + nPt + nPt + nDn + nPt,
      OUT + 12 + nPt + nPt + nDn, hie, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (refine (hag _ (by omega) (by omega)).trans ?_; simp (disch := ram_ne) only [Function.update_of_ne, Function.update_self]; done)
      | skip
    · intro v a
      have hi := hidxP v a
      refine (hag _ (by omega) (by omega)).trans ?_
      simp (disch := ram_ne) only [Function.update_of_ne]
      rw [Nat.add_assoc _ (v.val * nP), tC _ hi, ← Nat.add_assoc, hpcl]
    · intro v a
      have hi := hidxP v a
      refine (hag _ (by omega) (by omega)).trans ?_
      simp (disch := ram_ne) only [Function.update_of_ne]
      rw [Nat.add_assoc _ (v.val * nP), tB _ hi, ← Nat.add_assoc, hbin]
    · intro v a
      have hi := hidxP v a
      refine (hag _ (by omega) (by omega)).trans ?_
      simp (disch := ram_ne) only [Function.update_of_ne]
      rw [Nat.add_assoc _ (v.val * nP), tR _ hi, ← Nat.add_assoc, hrow]
    · intro v j
      have hi := hidxJ v j
      refine (hag _ (by omega) (by omega)).trans ?_
      simp (disch := ram_ne) only [Function.update_of_ne]
      rw [Nat.add_assoc _ (v.val * numJ), tM _ hi, ← Nat.add_assoc, hmid]
    · intro i hi
      have hi' : i < lΦ := hlΦ ▸ hi
      refine (hag _ (by omega) (by omega)).trans ?_
      simp (disch := ram_ne) only [Function.update_of_ne]
      rw [tP _ hi', hphi i hi]
  · simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
    exact back a (by omega)
  ram_time? []

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: visible kind data with projected blocks (`ModSr2LayVisKindProjStubs`)

`sr2lvk_data` (ModSr2LayVisKind) splits by whether some block's word is projected:
* every word unprojected (`proj = none`; every block factor dense): the dense visible route
  (ModSr2LayVisKind{Tup,Frame,Geo,…}, the visible/fixed/terminal kinds);
Its frames need the
  projected (sparse) frame layer: chunk part of the omitted word in the inner `ACU` bin, menu string
  + chunk table digits, `Sr2IncRec` neighbour ordinals (concise §4 "Visible", W12).
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lvkp_data.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end
