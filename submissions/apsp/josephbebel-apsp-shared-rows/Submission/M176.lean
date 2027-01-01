module

public import Submission.M128
public import Submission.M131
public import Submission.M138
public import Submission.M142
public import Submission.M144
public import Submission.M145
public import Submission.M151
public import Submission.M153
public import Submission.M155
public import Submission.M156
public import Submission.M157
public import Submission.M158
public import Submission.M159
public import Submission.M174
public import Submission.M175
public meta import Submission.M3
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
# ASM bucket T6, layer c: the set ties `er_hrs en_hns` (`ModSr2LayNestedKindRamTuAsASMT6c`)

Prefix `sr2lnkrtTuAsASMT6`.
* `_tr_etup`: `Tr (etup x) = EdgeT x` for `x ∈ sr2lcEdges`.
* `_rs_pt / _ns_pt`: pointwise `RS` / `NS` identities from the three mask bits.
* `_hrs / _hns`: `er_hrs` / `en_hns` for the choices `Ter q p = decide (bT (te q) p = 1)` etc. (`bT bE bP` = the builder values `_vT _vE _vP` of layer b),
  given the value bridges `hvT hvE hvP` (Hyp fields, `NU5Pl.sig.vT = if _sT ..` after the T6 fix in NU5b) and the NU5Pl ties (`hbb hvTs hvEs hvPs hte`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

theorem sr2lnkrtTuAsASMT6_tr_etup (pIn pOut nP : ℕ) {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F) :
    sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) =
    sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x := by
  have hm : sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x ∈ sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F :=
    (sr2lnkt_trips_mem_iff Γ t fp _ inst π F).2 ⟨x, hx, rfl⟩
  have hi : (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x =
      (sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F).idxOf (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x) := rfl
  have hlt := List.idxOf_lt_length_of_mem hm
  rw [hi]
  unfold sr2lnktTr
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

theorem sr2lnkrtTuAsASMT6_rs_gen (b : Bool) (l κ p : ℕ) {Tq Eq Pq : Bool}
    (hT : b = false → Tq = decide (p ∈ Γ.nktTgt fp t κ))
    (hE : b = true → Eq = decide (p ∈ (sr2lnktYOf Z t fp).env κ))
    (hP : Pq = decide (p ∈ Γ.nktTgt fp t l)) :
    ((if b then Eq else Tq) && Pq) = decide (p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) b l κ) := by
  unfold sr2lnktRS sr2lnktQ
  cases b
  · rw [hT rfl, hP]; simp [Finset.mem_inter]
  · rw [hE rfl, hP]; simp [Finset.mem_inter]

theorem sr2lnkrtTuAsASMT6_ns_gen (b : Bool) (l κ p : ℕ) {Tq Eq Pq Rq : Bool}
    (hT : b = false → Tq = decide (p ∈ Γ.nktTgt fp t κ))
    (hE : b = true → Eq = decide (p ∈ (sr2lnktYOf Z t fp).env κ))
    (hP : Pq = decide (p ∈ Γ.nktTgt fp t l)) (hR : Rq = decide (p ∈ Γ.nktReal t)) :
    (Rq && !Pq && !(if b then Eq else Tq)) = decide (p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) b l κ) := by
  unfold sr2lnktNS sr2lnktQ
  cases b
  · rw [hT rfl, hP, hR]; simp [Finset.mem_sdiff]
  · rw [hE rfl, hP, hR]; simp [Finset.mem_sdiff]

theorem sr2lnkrtTuAsASMT6_dec_ind {v : ℕ} {b : Bool} (h : (if b then 1 else 0 : ℕ) = v) : decide (v = 1) = b := by
  cases b <;> simp at h <;> simp [← h]

/-- Common facts of an edge `q`: the tuple of its stage tuple index is the edge's tuple, and the three decided bits. -/
theorem sr2lnkrtTuAsASMT6_bits (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (pIn pOut nP : ℕ)
    {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F)
    {τ : ℕ} (hτ : τ = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) (p : ℕ) :
    sr2lnkrtTuAsTQbb Z t fp inst π F τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 ∧
    (sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p =
      if (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 then
        decide (p ∈ Γ.nktTgt fp t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ)))
      else decide (p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1)) ∧
    (sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p =
      if (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 then
        decide (p ∈ (sr2lnktYOf Z t fp).env (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.2.1)
      else decide (p ∈ (sr2lnktYOf Z t fp).env (Z.famIx t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ))))) ∧
    sr2lnkrtTuAsTQP Z t fp inst π F τ p =
      decide (p ∈ Γ.nktTgt fp t (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).2.1) := by
  have hTr : sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ = sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x := by
    rw [hτ]; exact sr2lnkrtTuAsASMT6_tr_etup Z t fp inst π F pIn pOut nP hx
  have hb : sr2lnkrtTuAsTQbb Z t fp inst π F τ = (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1 := by
    unfold sr2lnkrtTuAsTQbb; rw [hTr]
  refine ⟨hb, ?_, ?_, ?_⟩
  · unfold sr2lnkrtTuAsNU5_sT
    rw [hb]
    cases (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold sr2lnkrtTuAsTQT; rw [hTr]
    · simp
  · unfold sr2lnkrtTuAsNU5_sE
    rw [hb]
    cases (sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x).1
    · simp
    · simp only [↓reduceIte]; unfold sr2lnkrtTuAsTQE; rw [hTr]
  · unfold sr2lnkrtTuAsTQP; rw [hTr]

variable {pIn pOut nP : ℕ} (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ)
  (xq : ℕ → Sr2lcEdge numR numJ nPv) (te : ℕ → ℕ) (bbf : ℕ → Bool) (nE : ℕ) (bT bE bP : ℕ → ℕ → ℕ)

/-- **`er_hrs`** (and the same for `en`): `RS = Q ∩ P` from the builder values. -/
theorem sr2lnkrtTuAsASMT6_hrs
    (hxqE : ∀ q < nE, xq q ∈ sr2lcEdges inst π F)
    (hte : ∀ q < nE, te q = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hbb : ∀ τ, bbf τ = sr2lnkrtTuAsTQbb Z t fp inst π F τ)
    (hT : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf (te q) p then 1 else 0) = bT (te q) p)
    (hE : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf (te q) p then 1 else 0) = bE (te q) p)
    (hP : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsTQP Z t fp inst π F (te q) p then 1 else 0) = bP (te q) p) :
    ∀ q < nE, ∀ p < Γ.nktNPos t,
      ((if bbf (te q) then decide (bE (te q) p = 1) else decide (bT (te q) p = 1)) && decide (bP (te q) p = 1)) =
        sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq q p := by
  intro q hq p hp
  obtain ⟨hb, hsT, hsE, hsP⟩ := sr2lnkrtTuAsASMT6_bits Z t fp inst π F lst qf pIn pOut nP (hxqE q hq) (hte q hq) p
  have dT := sr2lnkrtTuAsASMT6_dec_ind (hT q hq p hp)
  have dE := sr2lnkrtTuAsASMT6_dec_ind (hE q hq p hp)
  have dP := sr2lnkrtTuAsASMT6_dec_ind (hP q hq p hp)
  rw [dT, dE, dP, hbb, hb]
  unfold sr2lnkrtTuAsNU11_rs8
  exact sr2lnkrtTuAsASMT6_rs_gen Z t fp _ _ _ _
    (fun hb0 => by rw [hsT, hb0]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (fun hb1 => by rw [hsE, hb1]; simp only [↓reduceIte]; rfl) hsP

/-- **`en_hns`**: `NS = R \ P \ Q`. -/
theorem sr2lnkrtTuAsASMT6_hns
    (hxqE : ∀ q < nE, xq q ∈ sr2lcEdges inst π F)
    (hte : ∀ q < nE, te q = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hbb : ∀ τ, bbf τ = sr2lnkrtTuAsTQbb Z t fp inst π F τ)
    (hT : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf (te q) p then 1 else 0) = bT (te q) p)
    (hE : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf (te q) p then 1 else 0) = bE (te q) p)
    (hP : ∀ q < nE, ∀ p < Γ.nktNPos t, (if sr2lnkrtTuAsTQP Z t fp inst π F (te q) p then 1 else 0) = bP (te q) p) :
    ∀ q < nE, ∀ p < Γ.nktNPos t,
      (decide (p ∈ Γ.nktReal t) && !decide (bP (te q) p = 1) &&
        !(if bbf (te q) then decide (bE (te q) p = 1) else decide (bT (te q) p = 1))) =
        sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq q p := by
  intro q hq p hp
  obtain ⟨hb, hsT, hsE, hsP⟩ := sr2lnkrtTuAsASMT6_bits Z t fp inst π F lst qf pIn pOut nP (hxqE q hq) (hte q hq) p
  have dT := sr2lnkrtTuAsASMT6_dec_ind (hT q hq p hp)
  have dE := sr2lnkrtTuAsASMT6_dec_ind (hE q hq p hp)
  have dP := sr2lnkrtTuAsASMT6_dec_ind (hP q hq p hp)
  rw [dT, dE, dP, hbb, hb]
  unfold sr2lnkrtTuAsWP5a_nsMask
  exact sr2lnkrtTuAsASMT6_ns_gen Z t fp _ _ _ _
    (fun hb0 => by rw [hsT, hb0]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl) (fun hb1 => by rw [hsE, hb1]; simp only [↓reduceIte]; rfl) hsP rfl

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The family constants of the program groups (as `Pg`). -/
def sr2lnkrtTuAsASMTLBPar (ent : List IncFactor × ℕ) (cfg : Sr2lnkrtTuAsNU1Cfg) (pIn pOut : ℕ) : Sr2lnkrtTuAsWP1dPar :=
  ⟨pIn, pOut, sr2lnklG ent, cfg.eT, cfg.eE, cfg.eP, 8, cfg.bEg, cfg.bEr, cfg.bEn, cfg.bEc⟩

/-- **GEOMETRY BUNDLE of the TL/BE buckets**: the ties among the shared parameters, each stated ONCE.
`hpl`: `pl` is the NU5 placement of the data (TP17 `rfl`); `hznT hnIz hDWE hnW hhP hEDGE hPOOL`: the header `h = ASMGLh ..` (`rfl` after `subst hhd`) at `z`;
`hzE`: `z.nE = lst.length` (`nE = lst.length`, loader post `mu EDG = nE`); `hERdef hoffdef hpjdef`: run definitions of `ER off pj`. -/
structure Sr2lnkrtTuAsASMTLBGeo {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ) (PB : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (EDG POOL : ℕ) : Prop where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hznT : h.nT = z.nT
  hnIz : h.nI ≤ z.nI
  hDWE : h.DWE = sr2lnkrtTuLayDWE B0 z
  hnW : h.nW = z.nW
  hhP : h.P = PB
  hEDGE : h.EDGE = EDG
  hPOOL : h.POOL = POOL
  hzE : z.nE = lst.length
  hERdef : ER = sr2lnkrtTuAsNU4ER (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP) π F nP xq z.nE
  hoffdef : ∀ τ, off τ = ∑ i ∈ Finset.range τ, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR i
  hpjdef : ∀ τ, pj τ = ∑ i ∈ Finset.range τ, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cJ i

/-- The free-record `Fr` of `WP5d_toPar`, DEFINED from the choices (masks/times/word-lists are the T6 ones). -/
abbrev sr2lnkrtTuAsASMTLBFr {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ) (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) (Dm : ℕ)
    (h : Sr2lnkrtTuHv) (hb phSrc Wm tF w0 w1 w2 : ℕ) : Sr2lnkrtTuAsWP5aFree :=
  sr2lnkrtTuAsWP5dFr sg Λ hb phSrc (Γ.nktNPos t) Wm (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h (Γ.nktNPos t))
    (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h (Γ.nktNPos t)) (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h (Γ.nktNPos t))
    (sr2lnkrtTuNxMkT3 (15 * (sr2lnkrtTuAsASMT6_wr Γ 0).length + 30 * w0 + 200)
      (15 * (sr2lnkrtTuAsASMT6_wr Γ 1).length + 30 * w1 + 200)
      (15 * (sr2lnkrtTuAsASMT6_wr Γ 2).length + 30 * w2 + 200) Wm sg.sig_WnT (Γ.nktNPos t)) tF
    (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2)

/-- **THE SINGLE RESIDUAL of the TL/BE buckets (B8/B9)**, by bucket. Prefixes: `d_` T2 decoder (`ASMT2Hyp` minus the facts supplied by T4/T5), `i_`/`r5_` T5 loader/edge words,
`r4_`/`x4_` T4 ties/budget/SZ atoms, `p_` program group (T3), `pb_` bucket P words, `a_` SZ atoms, `o_` prologue ties, unprefixed SZ9 bundle (`Sr2lnkrtTuAsASMT3Sz` fields).
Data choices (the `Fr sg ..` of `WP5d_toPar`, `TUP PH ..`) are fields. -/
structure Sr2lnkrtTuAsASMTLBRes
    {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    : Type where
  -- T2 choices (the masks / times / words / `Fr` of `WP5d_toPar` are DEFINED, see `sr2lnkrtTuAsASMTLBFr`)
  sg : Sr2lnkrtTuAsWP5aFree
  hb : ℕ
  phSrc : ℕ
  Wm : ℕ
  tF : ℕ
  w0 : ℕ
  w1 : ℕ
  w2 : ℕ
  Wc : ℕ
  φs : ℕ → ℕ → ℕ → ℕ → ℤ
  -- T5 data
  TUP : ℕ
  PH : ℕ
  POOL : ℕ
  EDG : ℕ
  CLS : ℕ
  nbc : ℕ
  END : ℕ
  cls : List (ℕ × List ℕ)
  -- T3 program data
  body : Stmt
  Eb : Stmt
  pdivB : Stmt
  ppvB : Stmt
  HE : List Stmt
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  ip : ℕ
  hbP : ℕ
  -- T4 / SZ9 data (the `z = PSz ..` tie)
  cn : ℕ → ℕ
  nE : ℕ
  nB : ℕ
  nI : ℕ
  nF : ℕ
  numJ2 : ℕ
  nPJ : ℕ
  nPv2 : ℕ
  nTg : ℕ
  geo : Sr2lnkrtTuAsASMTLBGeo Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB PB done0 pl EDG POOL
  -- GEO-level extra tie of T5/T2
  hphSrcPH : phSrc = PH
  hcfgPH : cfg.phSrc = PH
  hcfgZb : cfg.Zb = Zb
  hzdef : z = sr2lnkrtTuAsPSz pl.lab cn nE nB nI nF numJ2 nPJ nPv2 nTg
  -- T2 (decoder)
  d_Wb : Sr2lnkrtTuAsASMT2Wb lim lim.space
  d_Wd : Sr2lnkrtTuAsASMTWord Z t h nP lim Zb Λ ks pl w8 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2)
  d_hFrame : F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs
  d_hex : h.ex 29 = nP ∧ h.ex 15 = numJ
  d_G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h
  d_hWnT : sg.sig_WnT = Γ.nktW
  d_hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT
  d_htF : tF = sr2lnkrtTuAsQTDbT sg.sig_WnT (Γ.nktNPos t) Wm
  d_hks : ks = Γ.ks
  d_hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_hb, Zb := Zb, phSrc := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sPV8, er_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_sN8, er_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tS8, er_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_tF8, er_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eS8, er_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPOOL8, en_sPA8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sPA8, en_snPv8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snPv8, en_sN8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_sN8, en_snP8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snP8, en_snJ8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_snJ8, en_tS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tS8, en_tF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_tF8, en_eS8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eS8, en_eF8 := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).en_eF8 } { sig_FT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT, sig_TabT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT, sig_MetaT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT, sig_WM0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T, sig_WM1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T, sig_WmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT, sig_RmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT, sig_WnT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT, sig_wmT := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT, sig_wm0T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T, sig_wm1T := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T, sig_FP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP, sig_TabP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP, sig_MetaP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP, sig_WM0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P, sig_WM1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P, sig_WmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP, sig_RmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP, sig_WnP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP, sig_wmP := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP, sig_wm0P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P, sig_wm1P := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P, sig_FE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE, sig_TabE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE, sig_MetaE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE, sig_WM0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E, sig_WM1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E, sig_WmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE, sig_RmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE, sig_WnE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE, sig_wmE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE, sig_wm0E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E, sig_wm1E := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E, sig_HYE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE, sig_wyE := (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE } Dm h Λ ks
  d_hPA : h.PA = Γ.PA t
  d_hth : h.t = t
  d_eg_hKc : h.Kc = Γ.Kc
  d_hG : Λ.G = sr2lnklG ent
  d_hnP1 : 1 ≤ nP
  d_htG : 1 ≤ t * sr2lnklG ent
  d_hKc : 1 ≤ Γ.Kc
  d_sig_NT : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1T
  d_sig_NP : Sr2lnkrtTuChAMkT lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1P
  d_sig_NE : Sr2lnkrtTuChAMkE lim.word Λ (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_JE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_RmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_ME (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (Γ.nktNPos t) (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_XE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wmE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wm1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_wyE
  d_hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaT (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1T (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FT Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnT (pl.xv τ) p)
  d_hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaP (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1P (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FP Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnP (pl.lv τ) p)
  d_hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM0E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_TabE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_MetaE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WM1E (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_HYE (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_FE Λ h.t h.Kc ks (sr2lnkrtTuAsASMTLBFr Γ t sg Λ ks Dm h hb phSrc Wm tF w0 w1 w2).sig_WnE (pl.κv τ) p)
  d_hPVh : h.PV = Γ.PV t
  -- T6 (staged words / masks): atoms
  m_dweV : ℕ → ℕ
  m_hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, m_dweV) ∈ done0
  m_hdv : ∀ idx, m_dweV idx = sr2lnkrtTuAsTQwe Z t fp π lst (idx / (3 * Z.nBlk t)) (idx % (3 * Z.nBlk t))
  m_hnW3 : z.nW = 3 * Z.nBlk t
  m_hAer : sr2lnkrtTuChAE B0 z ≤ pl.er.A
  m_hAen : sr2lnkrtTuChAE B0 z ≤ pl.en.A
  m_hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  m_hSp : 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + pl.nE * h.nW) + 2 ≤ lim.space
  m_NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) lim.space sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2
  -- T5 (loader memory + edge words)
  i_Room : Sr2Room csr lim TUP
  i_hTB : TUP ≤ B0
  i_hB0PB : B0 ≤ PB
  i_hEE : E ≤ EDG
  i_hEND : END ≤ PB
  i_hEDGPB : EDG ≤ PB
  i_hPBsp : PB ≤ lim.space
  i_hPHle : PH + F.nCls ≤ TUP
  i_hPH : Sr2lcPhasesAt μ0 PH F.nCls ξ
  i_hw2Z : 2 ^ w ≤ Zb
  i_hPoolIn : ∀ j : Fin numJ, μ0 (POOL + j.val) = ((π j).val : ℤ)
  i_hPoolB : POOL + numJ ≤ TUP
  i_Loc : Sr2lcEdgesLoc μ0 EDG CLS nbc END inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup cls
  i_hLst : Sr2lnkrtTuAsASMT5Lst μ0 EDG inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup lst
  i_hxq : ∀ q < lst.length, lst[q]? = some (xq q)
  i_hxqmem : ∀ q, xq q ∈ lst
  i_hLab : ∀ x ∈ sr2lcEdges inst π F, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x < h.nT
  i_hqf : ∀ τ < h.nT, ∃ x, lst[qf τ]? = some x ∧ (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x = τ
  i_hnR : numR ≤ Zb
  i_hnJ : numJ ≤ Zb
  i_hnPv : nPv ≤ Zb
  i_hnW : h.nW ≤ Zb
  i_hnPz : pl.nP ≤ Zb
  i_hnCls : F.nCls ≤ Zb
  i_hw8 : w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
  i_ha1def : a1q = fun q => sr2lnkrtTuJiPv π (xq q).2.1.val
  i_hvB : sr2lnkrtTuAsASMVofOK pl.lab h.nT vofB
  i_hrB : sr2lnkrtTuAsASMRclOK pl.lab h.nT Zb rclB
  i_hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP
  i_hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  i_hEsp : E ≤ lim.space
  i_hdoneE : ∀ t' ∈ done0, t'.1 + t'.2.1 ≤ E
  i_hDWEsp : h.DWE ≤ lim.space
  r5_hEI0 : csr.eOff numR = 0 → csr.E_I ≤ B0 ∧ csr.E_D ≤ B0
  r5_hLV0 : csr.lOff (numR * numJ) = 0 → csr.L_VAL ≤ B0
  r5_hST0 : numI * numJ = 0 → csr.T_TAB ≤ B0
  r5_hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  r5_hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  r5_hmP : pl.itm.PH = pl.ph.A
  r5_hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls
  -- T4 (ties, budget, SZ atoms)
  r4_hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  r4_hqf : ∀ τ, qf τ ≤ z.nE
  r4_hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  r4_ctxR : Sr2lnkrtTuFmR Λ lim.word lim.space PB D μ0 h.P h.Kc ks
  r4_ctxF : Sr2lnkrtTuNxFr lim.space PB D μ0 h.FR h.nTg h.nF h.nB dg Dm
  r4_ctxnB : h.nB = h.t * Λ.G * h.Kc
  r4_ctxextF : E ≤ h.FR ∨ h.FR + h.nB * (h.nTg + h.nF) ≤ B0
  r4_ctxlP : Λ.lP = 3 + sr2lnkrtTuSlP
  r4_ctxlt : Λ.lt = 3 + sr2lnkrtTuSlt
  r4_ctxlK : Λ.lK = 3 + sr2lnkrtTuSlK
  r4_hTag : Z.nTag t ≤ Zb
  r4_hFam : Z.nFam t ≤ Zb
  r4_hnI0 : 0 < h.nI
  r4_hnIdef : h.nI = sr2lnktNI Z t
  r4_h1J : 1 ≤ numJ
  r4_hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  r4_hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  r4_hpInZ : pIn ≤ Zb
  r4_hpOutZ : pOut ≤ Zb
  x4_hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  x4_hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  x4_hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  x4_hEPB : E ≤ PB
  x4_hZsp : 2 * Zb ≤ lim.space
  x4_hd : d + 3 < lim.depth
  x4_hChAE : sr2lnkrtTuChAE B0 z ≤ E
  x4_hnPle : nP ≤ nPv
  x4_hnPvInv : nPv ≤ z.nInv
  -- SZ9 bundle
  SZN : ℕ
  SZE : ℚ
  SZEe : ℚ
  SZC1 : ℝ
  SZC3 : ℝ
  SZC4 : ℝ
  SZnU : ℕ
  SZnSE : ℕ
  SZnSL : ℕ
  SZnEd : ℕ
  SZnPos : ℕ
  SZnGb : ℕ
  SZnUb : ℕ
  SZcapA : ℕ
  SZeRec : ℕ
  SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec
  hnEd : pl.nE ≤ SZnEd
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos
  x4_hU : sr2lnkrtTuFiIB pl.lab h.nT ≤ SZnU
  x4_hEz : sr2lnkrtTuFeRB pl.lab h.nT ≤ SZnSE
  x4_hL : sr2lnkrtTuFeSB pl.lab h.nT ≤ SZnSL
  a_ : Sr2lnkrtTuAsASMTAtoms SZN SZE SZC1 SZC3 SZC4 Zb w z.totW
  -- program group (T3 `_prog` inputs)
  p_hAt : Sr2lnkraAt P nl ip hbP body (sr2lnkrtTuAsTP17H Eb HE sp hbP pdivB ppvB)
  p_hnl : sp.nl = nl
  p_hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut)
  p_hhb : cfg.hb = hbP + 1 + HE.length
  p_hpS : pS = sr2lnkrtTuAsNU1P (hbP + 1 + HE.length) 26
  p_hpG : pG = sr2lnkrtTuAsNU1P (hbP + 1 + HE.length) 32
  p_hStd : Std lim
  p_hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs (sr2lnkrtTuAsASMTLBPar ent cfg pIn pOut), ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D
  -- bucket P words
  pb_hWb : ((PB + D + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  pb_hBW : ((PB + D + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word
  -- prologue ties (WP5bOut; supplier `sr2lnkrtTuAsASMTLB_ties` / `sr2lnkrtTuAsWP5b_ties`)
  o_O : Sr2lnkrtTuAsWP5bOut h numR numJ pl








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
# ASM LM (a): TLB mismatches 1-4 (`ModSr2LayNestedKindRamTuAsASMLMa`)

Prefix `sr2lnkrtTuAsASMLM`. Agent LM. Pure additions.

(1) `TP15Tail lim ..` does NOT lift from `lim0 = WP5bLim0 lim (PB+D)` to `lim`: `Sr2lnkrtTuNum.G.hW : lim.space + 4000 * Zb <= lim.word` (and `C : Ctx .. lim.space`)
mention `lim.space`, which is unconstrained above. The lift must be done at the level of `Meets`: `sr2lnkrtTuAsASMLM_TP15_meets_lim0` (TP15Res at lim0 -> Meets at lim).
(2) `sr2lnkrtTuAsASMLM_csr_transport` (+ `_hmem`, `_TUP_lt_EDG`).
(3) `sr2lnkrtTuAsASMLM_tie`, `_ties`, `_layout`.
(4) `sr2lnkrtTuAsASMLM_etup` (`rfl`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-! ### (1) the lift at the level of `Meets` -/


/-! ### (2) csr memory transport -/

theorem sr2lnkrtTuAsASMLM_lOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ numR * numJ) : csr.lOff a ≤ csr.lOff b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (by omega)).trans (csr.hlOff_mono b (by omega))

theorem sr2lnkrtTuAsASMLM_TUP_lt_EDG {PB TUP bT EDG bE : ℕ} (hPBt : PB = TUP + bT) (hEDGe : EDG + bE = PB)
    (hbE : bE + 1 ≤ bT) : TUP + 1 ≤ EDG := by omega

theorem sr2lnkrtTuAsASMLM_hmem {EDG : ℕ} {μ0 μ1 : ℕ → ℤ} (hmem : ∀ a < EDG, a ≠ EDG - 1 → μ1 a = μ0 a) :
    ∀ a < EDG - 1, μ1 a = μ0 a := fun a ha => hmem a (by omega) (by omega)

/-- **csr transport**: the CSR arrays (all below `TUP`, `Sr2Room.below`) survive any memory change that fixes the cells `< EDG - 1`
(`Hdr.hmem` + `TUP + 1 <= EDG` from `hPBt hEDGe hbE`). The six addresses and `eOff lOff eI eD` are unchanged (`_fields`). -/
def sr2lnkrtTuAsASMLM_csr_transport {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ1 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {TUP EDG : ℕ} (hbelow : ∀ a, sr2stIn csr a → a < TUP) (hTE : TUP + 1 ≤ EDG)
    (hμ : ∀ a < EDG - 1, μ1 a = μ0 a) : SrListCsr inst μ1 :=
  have hq : ∀ a, sr2stIn csr a → μ1 a = μ0 a := fun a ha => hμ a (by have := hbelow a ha; omega)
  have hreg : ∀ (v : Fin numR) (j : Fin numJ) p, p < csr.lOff (v.val * numJ + j.val + 1) →
      sr2stIn csr (csr.L_VAL + p) := fun v j p hp => by
    have h1 : (v.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ v.2
    have h2 : (v.val + 1) * numJ = v.val * numJ + numJ := by ring
    have := j.2
    have hm := sr2lnkrtTuAsASMLM_lOff_mono csr (v.val * numJ + j.val + 1) (numR * numJ) (by omega) le_rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  { csr with
    hT := fun i j => by
      have hij : i.val * numJ + j.val < numI * numJ := by
        have h1 : (i.val + 1) * numJ ≤ numI * numJ := Nat.mul_le_mul_right _ i.2
        have h2 : (i.val + 1) * numJ = i.val * numJ + numJ := by ring
        have := j.2
        omega
      rw [hq _ (Or.inl ⟨by omega, by omega⟩)]
      exact csr.hT i j
    heOff_mem := fun v hv => by
      rw [hq _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
      exact csr.heOff_mem v hv
    he_mem := fun p hp => by
      rw [hq _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))), hq _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
      exact csr.he_mem p hp
    hlOff_mem := fun idx hidx => by
      rw [hq _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
      exact csr.hlOff_mem idx hidx
    hl_sorted := fun v j p₁ p₂ h1 h12 h2 => by
      rw [hq _ (hreg v j p₁ (by omega)), hq _ (hreg v j p₂ h2)]
      exact csr.hl_sorted v j p₁ p₂ h1 h12 h2
    hl_mem_iff := fun v j l => by
      refine (csr.hl_mem_iff v j l).trans ⟨fun ⟨p, a, b, c⟩ => ⟨p, a, b, (hq _ (hreg v j p b)).trans c⟩,
        fun ⟨p, a, b, c⟩ => ⟨p, a, b, (hq _ (hreg v j p b)).symm.trans c⟩⟩ }


/-! ### (3) header ties -/

structure Sr2lnkrtTuAsASMLMTie {numR numJ nPv : ℕ} (N nE nI nP : ℕ) (B0 : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  psEIc : q.psEIc = pl.psEI.c
  psPH : q.cZ + 1 = pl.psPH.c
  psLO : q.numRJ + 3 = pl.psLO.c
  psLV : q.lvN = pl.psLV.c
  psST : q.nIc = pl.psST.c
  nI : nI = pl.nI
  nLm : pl.nLm = pl.nI
  EI : q.EI = pl.ei.Src
  ED : q.ED = pl.ed.Src
  EO : q.EO = pl.ox.Tt
  oxJ : q.numR + 1 = pl.ox.nJ
  TS : q.TS = pl.st.Tt
  stJ : q.numJ = pl.st.nJ
  PH : q.PH = pl.ph.Src
  phC : q.cZ = pl.ph.nC
  LO : q.LO = pl.lo.Src
  loC : q.numRJ + 1 = pl.lo.nC
  LV : q.LV = pl.lv'.Src
  lvC : q.lvN = pl.lv'.nC
  N : N = pl.sig.N
  DD : q.DD = pl.sig.DD
  OJ : q.OJ = pl.OJa
  sbA : q.sbA = pl.sbA
  JOF : q.JOF = pl.tt.JB
  sigA : q.sigA = pl.tt.SG
  ow : sr2lnkrtTuLayOW B0 = pl.OWa
  qR : q.numR = numR
  qJ : q.numJ = numJ
  nP : nP = pl.nP
  egA : u.egA = pl.eg.A
  erA : u.erA = pl.er.A
  enA : u.enA = pl.en.A
  ecA : u.ecA = pl.ec.A
  srA : u.srA = pl.srA
  rzA : u.rzA = pl.R0
  gsA : u.gsA = pl.gsA
  nE : nE = pl.nE
  cZ : q.cZ = pl.cZ
  DUMJ : q.numRJ + 1 = pl.DUMJ

/-- The WP5bOut adapter from the corrected tie (replaces `sr2lnkrtTuAsASMTLB_ties`, whose `T.Cr T.Cj` inputs are false). -/
theorem sr2lnkrtTuAsASMLM_ties {numR numJ nPv : ℕ} {P t Kc FR nF nB PV PA numJ' nP' EDG POOL N nE CLS nTg nP pO B0 Wc : ℕ}
    {z : Sr2lnkrtTuSz} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn} {h : Sr2lnkrtTuHv}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ' / nP' + 1) 2 PA EDG POOL q.numR with
      ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u })
    {N' : ℕ} (T : Sr2lnkrtTuAsASMLMTie N' nE (nTg / nF) nP B0 q u pl) (h54 : h.ex 54 = pl.sig.N)
    (hC6 : pl.ID + (z.nT + 1) = pl.CRa) (hC7 : pl.ID + (3 * z.nT + 1) = pl.CJa) :
    Sr2lnkrtTuAsWP5bOut h numR numJ pl := by
  subst hhdef
  exact ⟨T.psEIc, T.psPH, T.psLO, T.psLV, T.psST, T.nI, T.EI, T.ED, ⟨T.EO, T.oxJ⟩, ⟨T.TS, T.stJ⟩, ⟨T.PH, T.phC⟩,
    ⟨T.LO, T.loC⟩, ⟨T.LV, T.lvC⟩, ⟨h54, T.DD⟩, ⟨hC6, hC7, T.OJ, T.sbA, T.JOF, T.sigA, T.ow⟩, T.egA, T.erA, T.enA, T.ecA, hC6, hC7, T.sbA, T.qR, T.qJ, T.nP, T.srA, T.rzA, T.nI.trans T.nLm.symm, T.cZ, T.DUMJ,
    T.gsA, T.nE⟩

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)

/-- The layout equations `pl.ID + (nT+1) = pl.CRa`, `pl.ID + (3 nT+1) = pl.CJa` at the `NU5Pl` placement (`hC6 hC7` of `_ties`). -/
theorem sr2lnkrtTuAsASMLM_layout {done0 : List Sr2lnkrtTuChATab} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0))
    (hhT : h.nT = z.nT) :
    pl.ID + (z.nT + 1) = pl.CRa ∧ pl.ID + (3 * z.nT + 1) = pl.CJa := by
  subst hpl
  constructor
  · rfl
  · show sr2lnkrtTuChAID B0 z + (3 * z.nT + 1) = sr2lnkrtTuChACJ B0 z
    unfold sr2lnkrtTuChACJ sr2lnkrtTuChACN sr2lnkrtTuChACR
    omega

/-- **`TD16Tie` minus `Cr Cj`, from the S3 inputs plus six extra equations.**
Extra (beyond `ASMS3_hTie`): `hqOJ hqJOF` (TP17q `rfl`), `hN : N = Γ.nktNPos t`, `hWc : q.Wc = Γ.nktW`, `hKc : q.Kc = Γ.Kc`, `hPHs : PH = cfg.phSrc`, `hnI : nI = h.nI`, `hnE : nE = z.nE`, `hnP : nP = pl.nP`
(`pl.nP` is `nP` by `rfl` at `NU5Pl`; stated as `pl.nP = nP` is available by `rfl`). -/
theorem sr2lnkrtTuAsASMLM_tie {PH : ℕ} {done0 : List Sr2lnkrtTuChATab} {N nE nI : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn} {FiIB : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0))
    (hdn : ∀ t' ∈ done0, t'.1 + t'.2.1 ≤ sr2lnkrtTuChAE B0 z)
    (hhT : h.nT = z.nT)
    (hqT : q.nT = h.nT) (hqE : q.nE = z.nE) (hqEnd : q.End = sr2lnkrtTuLayEnd B0 z)
    (hqV : q.VOF = sr2lnkrtTuLayVOF B0 z) (hqR : q.RCL = sr2lnkrtTuLayRCL B0 z) (hqI : q.nI = h.nI)
    (hqG : q.nTg = z.nTg)
    (hQc : sr2lnkrtTuAsWP2Qc csr PH q)
    (hnGc : q.nGc = sr2lnklG ent) (hcZ : q.cZ = F.nCls)
    (hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩)
    (hFi : FiIB = sr2lnkrtTuFiIB pl.lab h.nT) (hPHa : PHa = q.phA)
    (hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) (hqJOF : q.JOF = sr2lnkrtTuLayJOF B0 z)
    (hN : N = Γ.nktNPos t) (hWc : q.Wc = Γ.nktW) (hKc : q.Kc = Γ.Kc) (hPHs : PH = cfg.phSrc)
    (hnI : nI = h.nI) (hnE : nE = z.nE) :
    Sr2lnkrtTuAsASMLMTie N nE nI nP B0 q u pl := by
  obtain ⟨hqNR, hqJ, hqTS, hqEO, hqEI, hqED, hqLO, hqLV, hqPH, hqNI, hqEc, hqLv⟩ := hQc
  have hA : Sr2lnkrtTuAsASMS3Fld h z B0 PHa (sr2lnkrtTuAsPL1S0 B0 z done0) (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls
      (sr2lnklG ent) numI pl := by
    subst hpl; exact sr2lnkrtTuAsASMS3_fld Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB _
  have hS0 : sr2lnkrtTuAsPL1S0 B0 z done0 = q.lamB + q.nTg := by
    rw [sr2lnkrtTuAsASMS3_S0 B0 z done0 hdn, hqG]
    show _ = q.End + (5 * q.nT + 2) + _
    rw [hqEnd, hqT, hhT]; rfl
  have N' := sr2lnkrtTuAsASMS3_nat hA hS0 hqT hqE hqNR hqJ hqEc hqLv hqNI hnGc hcZ hu hFi
  have hlo : q.numRJ = numR * numJ := by
    show q.numR * q.numJ = _
    rw [hqNR, hqJ]
  have hOJ : pl.OJa = sr2lnkrtTuLayOJ B0 z := by subst hpl; rfl
  have hJB : pl.tt.JB = sr2lnkrtTuLayJOF B0 z := by subst hpl; rfl
  have hSG : pl.tt.SG = pl.sig.A := by subst hpl; rfl
  have hEI : pl.ei.Src = csr.E_I := by subst hpl; rfl
  have hED : pl.ed.Src = csr.E_D := by subst hpl; rfl
  have hEO : pl.ox.Tt = csr.E_OFF := by subst hpl; rfl
  have hTS : pl.st.Tt = csr.T_TAB := by subst hpl; rfl
  have hLO : pl.lo.Src = csr.L_OFF := by subst hpl; rfl
  have hLV : pl.lv'.Src = csr.L_VAL := by subst hpl; rfl
  have hphS : pl.ph.Src = cfg.phSrc := by subst hpl; rfl
  have hphC : pl.ph.nC = F.nCls := by subst hpl; rfl
  have hloC : pl.lo.nC = numR * numJ + 1 := by subst hpl; rfl
  have hlvC : pl.lv'.nC = csr.lOff (numR * numJ) := by subst hpl; rfl
  have hsN : pl.sig.N = Γ.nktNPos t := by subst hpl; rfl
  have hsDD : pl.sig.DD = Γ.nktW * 3 * Γ.Kc := by subst hpl; rfl
  have hpnP : pl.nP = nP := by subst hpl; rfl
  have hR0 : pl.R0 = pl.rz.A := by subst hpl; rfl
  have hcZ' : pl.cZ = F.nCls := by subst hpl; rfl
  have hDUMJ : pl.DUMJ = numR * numJ + 1 := by subst hpl; rfl
  have hOW : pl.OWa = sr2lnkrtTuLayOW B0 := hA.ow
  exact
    { psEIc := hqEc.trans hA.psEIc.symm
      psPH := by rw [hcZ, hA.psPHc]
      psLO := by rw [hlo, hA.psLOc]
      psLV := hqLv.trans hA.psLVc.symm
      psST := hqNI.trans hA.psSTc.symm
      nI := hnI.trans hA.nI.symm
      nLm := hA.nLm
      EI := by rw [hqEI, hEI]
      ED := by rw [hqED, hED]
      EO := by rw [hqEO, hEO]
      oxJ := by rw [hqNR, hA.oxnJ]
      TS := by rw [hqTS, hTS]
      stJ := hqJ.trans hA.stnJ.symm
      PH := by rw [hqPH, hPHs, hphS]
      phC := by rw [hcZ, hphC]
      LO := by rw [hqLO, hLO]
      loC := by rw [hlo, hloC]
      LV := by rw [hqLV, hLV]
      lvC := by rw [hqLv, hlvC]
      N := hN.trans hsN.symm
      DD := by
        show 3 * q.Wc * q.Kc = _
        rw [hsDD, hWc, hKc]; ring
      OJ := by rw [hqOJ, hOJ]
      sbA := N'.e141
      JOF := by rw [hqJOF, hJB]
      sigA := by rw [hSG]; exact N'.e150
      ow := hOW.symm
      qR := hqNR
      qJ := hqJ
      nP := hpnP.symm
      egA := N'.e102
      erA := N'.e103
      enA := N'.e104
      ecA := N'.e105
      srA := N'.e106
      rzA := by rw [hR0]; exact N'.e107
      gsA := N'.e108
      nE := hnE.trans hA.nE.symm
      cZ := by rw [hcZ, hcZ']
      DUMJ := by rw [hlo, hDUMJ] }

end

/-! ### (4) the family tie -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN g: the lim0 design (`ModSr2LayNestedKindRamTuAsASMFg`)

`Sr2lnkrtTuAsASMFRes3` = `FRes2` WITHOUT `TL`, `BE` (now produced by `ASMTLB_TL`/`_BE` from `Sr2lnkrtTuAsASMTLBRes`, `ASMEIn`, `hT`).
`sr2lnkrtTuAsASMF_res3` : `FRes3 + TLBRes + ASMEIn + hT + csr transport facts + hlim : lim.space = PB + D -> EZRes lim ..`.
EZRes/FRes are generic in `lim`; for the lim0 design instantiate `lim := sr2lnkrtTuAsWP5bLim0 lim (PB + D)` (then `hlim := rfl`); the loader uses the input `nP, π`.
The layout uses `nPv, πv` for the virtual pool. For the nested instance use `πv := fam.pv π`
and `nPt := nP`. The final tuple records have the original output width. The csr at `mu1` is `ASMLM_csr_transport` of the loader-side csr (`hbelow hTE hmu`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG


structure Sr2lnkrtTuAsASMFRes3 (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) (Y : ℕ) (par : Sr2lnkrtTuAsWP1dPar)
    (Wc : ℕ)
    (loc : ℕ → ℤ)
    (μ1 : ℕ → ℤ)
    (c : ℕ)
    (M : ℕ)
    (P : ℕ)
    (numJ : ℕ)
    (nP : ℕ)
    (pO : ℕ)
    (Scr : ℕ)
    (t : ℕ)
    (Kc : ℕ)
    (nTg : ℕ)
    (nF : ℕ)
    (nB : ℕ)
    (PA : ℕ)
    (PV : ℕ)
    (pdiv : ℕ)
    (ppv : ℕ)
    (iDiv : ℕ)
    (iPow : ℕ)
    (iLog : ℕ)
    (Dpv : ℕ)
    (Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG : ℕ)
    (nE : ℕ)
    (CLS : ℕ)
    (nT : ℕ)
    (TUP : ℕ)
    (N : ℕ)
    (B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr : ℕ)
    (pB : ℕ)
    (pIB : ℕ)
    (Tfr : ℕ)
    (Tb : ℕ)
    (Tib : ℕ)
    (Mfr : (ℕ → ℤ) → Prop)
    (Mb : (ℕ → ℤ) → Prop)
    (Mt : (ℕ → ℤ) → Prop)
    (Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB : ℕ)
    (D : ℕ)
    (E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' : ℕ)
    (numJ' : ℕ)
    (nPv' : ℕ)
    (jFR : ℕ)
    (jPOOL : ℕ)
    (jPB : ℕ)
    (K : ℕ)
    (FR : ℕ)
    (POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 : ℕ)
    (K3 : ℕ)
    (hb : ℕ)
    (Q0d : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    (Zb : ℕ)
    (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ)
    (dg : ℕ → ℕ)
    (Dm : ℕ)
    (pS : ℕ)
    (pG : ℕ)
    (fin : Stmt)
    (Tld : ℕ)
    (Tfin : ℕ)
    (cP : ℕ)
    (cF : ℕ)
    (Zc : ℕ)
    (Y1 : ℕ)
    (Q0 : ℕ)
    (nU : ℕ)
    (mE : ℕ)
    (nSE : ℕ)
    (nE2 : ℕ)
    (mL : ℕ)
    (nSL : ℕ)
    (nI : ℕ)
    (nT2 : ℕ)
    (cR : ℕ → ℕ)
    (cJ : ℕ → ℕ)
    (iE : ℕ)
    (ne : ℕ)
    (np : ℕ)
    (cE : ℕ)
    (dE : ℕ)
    (sb : ℕ)
    (RECE : ℕ)
    (numI : ℕ)
    (w : ℕ)
    (doneIB : List Sr2lnkrtTuChATab)
    (Lp1 : List Sr2lnkrtTuChAStg)
    (Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ))
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (Ds : List Sr2lnkrexE) (tau : ℕ → ℕ)
    (lab : Sr2ltmLab numR' numJ' nPv') (cn : ℕ → ℕ) (numRq TS EO EI ED LO LV PH psEIc lvN nGc nIc : ℕ)
    : Type where
  hnE0 : 0 < nE
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ1 a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hlab : lab.nT = nT
  pt : Sr2lnkrtTuAsWP1dPTies pl hb
  hIDt : pl.ID = sr2lnkrtTuChAID B0 z
  hCRt : pl.CRa = sr2lnkrtTuChACR B0 z
  hCJt : pl.CJa = sr2lnkrtTuChACJ B0 z
  l : Sr2lnkrtTuAsASMFResL h pl par B0 D E
  hDpv : np + Dpv ≤ D
  hEge : sr2lnkrtTuChAE B0 z ≤ E
  p : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) B0 TUP P Scr PV z q u
  p2 : Sr2lnkrtTuAsASMFResP2 PB Y z
  inst' : SrListInst q.numR numI numJ w
  /-- ASMR1BRes fixes the front bound to 4 * (N ^ TSK)^3.
  The tail bound Zb is independent of it. -/
  Zfront : ℕ
  s7 : Sr2lnkrtTuAsASMLive (W := lim.word) (S := lim.space) (Zb := Zfront) (Ds := Ds) lim P' d pB PB D B0 E z
    P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO tau Q0d hb μ1 Scr Dpv q u doneIB done0 nT pIB Tfr Tb Tib pl.CRa S0 L hk hL nc om η N es hnc hη numI w inst'
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3180) ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr) (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0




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


/-! Basic facts for the positive branch of the tuple package. They use the
canonical (clamped) CSR, the small limit and the actual post-loader memory. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def Y (I : Sr2lnkrtTuAsASMCase A) := sr2lnkrtTuAsWP4eY L nc η I.ps
def Zb (I : Sr2lnkrtTuAsASMCase A) := Sr2lnkrtTuAsASMDesign.edgeBound S L nc η I.N I.es

variable {I : Sr2lnkrtTuAsASMCase A}
theorem Ok.g0 (H : I.Ok) : Sr2lnkrtTuAsASMPG0 I.lim I.PB (sr2lnkrmNp L.nb 0) I.dp :=
  sr2lnkrtTuAsASMP_G0 H.hok (sr2lnkrtTuAsWP4e_s7 L nc η)

theorem Ok.p_hStd (H : I.Ok) : Std I.lim :=
  sr2lnkrtTuAsWP1d_std_of_ok H.hok (sr2lnkrtTuAsWP4e_s7 L nc η)

theorem Ok.i_hPBsp (H : I.Ok) : I.PB ≤ I.lim.space :=
  H.hlim.symm ▸ Nat.le_add_right _ _

theorem Ok.hDpv (H : I.Ok) : sr2lnkrmNp L.nb 0 + sr2lnkrtTuAsWP3Dpv ≤ I.D := by
  have h := H.g0.hspP
  rw [H.hlim, Nat.add_assoc] at h
  exact Nat.le_of_add_le_add_left h

theorem Ok.hNall (H : I.Ok) : QE.N0 η ≤ I.N ∧ 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ I.N ∧
    sr2lnkreWn3 L nc ≤ I.N ∧ 1 ≤ I.N :=
  (sr2lnkrtTuAsWP4e_pkgNeed L nc QE.need (sr2lnkrtTuAsASMEdC QE.c0) (sr2lnkrtTuAsASMEdD L nc om QE.d0) QE.N0).hN0 η I.N
    (le_trans (le_max_left _ _) H.hN)

theorem Ok.hZb (H : I.Ok) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hη : 0 < η) : I.Zb ≤ I.Y := by
  obtain ⟨h, h'⟩ := sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom
  exact sr2lnkrtTuAsWP4e_Zb_le H.hNall.2.2.2 h h'





variable {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem Loaded.hTE (B : I.Loaded r μ' CLS nE nT) : I.TUP + 1 ≤ I.EDG := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  exact sr2lnkrtTuAsASMLM_TUP_lt_EDG hd.hPBt hd.hEDGe hd.hbE

theorem Loaded.hμ (B : I.Loaded r μ' CLS nE nT) : ∀ a < I.EDG - 1, I.mem μ' a = I.μ a := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  exact sr2lnkrtTuAsASMLM_hmem hd.hmem

theorem Loaded.hlow (B : I.Loaded r μ' CLS nE nT) : ∀ a < I.TUP, I.mem μ' a = I.μ a :=
  fun a ha => B.hμ a (by have := B.hTE; omega)

theorem Loaded.i_hEDGPB (B : I.Loaded r μ' CLS nE nT) : I.EDG ≤ I.PB := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  exact hd.hEDGlt.le

theorem Loaded.i_hPH (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) :
    Sr2lcPhasesAt (I.mem μ') I.PH (I.fam.frame I.φ).nCls I.ξ := by
  intro c hc
  rw [B.hlow _ (by have := H.hpb; omega)]
  exact H.hph c hc

theorem Loaded.i_hPoolIn (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) :
    ∀ j : Fin I.numJ, I.mem μ' (I.POOL + j.val) = ((I.π j).val : ℤ) := by
  intro j
  rw [B.hlow _ (by have := H.pre.pool_below; have := j.isLt; omega)]
  exact H.pre.pool.1 j

def Loaded.csr1 (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) : SrListCsr I.inst (I.mem μ') :=
  sr2lnkrtTuAsASMLM_csr_transport I.csr H.pre.room.below B.hTE B.hμ

theorem Loaded.i_Room (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) : Sr2Room (B.csr1 H) I.lim I.TUP := by
  refine ⟨H.pre.room.below, H.pre.room.sentinel, ?_⟩
  intro p hp
  change p < I.csr.lOff (I.numR * I.numJ) at hp
  change 0 ≤ I.mem μ' (I.csr.L_VAL + p) ∧ I.mem μ' (I.csr.L_VAL + p) < 2 ^ I.w
  rw [B.hlow _ (by have := H.hblw.2.1; omega)]
  exact H.pre.room.lrange p hp

theorem Loaded.empty_starts (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) {B0 : ℕ} (ht : I.TUP ≤ B0) :
    ((B.csr1 H).eOff I.numR = 0 → (B.csr1 H).E_I ≤ B0 ∧ (B.csr1 H).E_D ≤ B0) ∧
    ((B.csr1 H).lOff (I.numR * I.numJ) = 0 → (B.csr1 H).L_VAL ≤ B0) ∧
    (I.numI * I.numJ = 0 → (B.csr1 H).T_TAB ≤ B0) := by
  obtain ⟨_,hl,hts,_,hi,hd⟩ := H.hblw
  exact ⟨fun _ => ⟨(Nat.le_add_right _ _).trans (hi.trans ht), (Nat.le_add_right _ _).trans (hd.trans ht)⟩,
    fun _ => (Nat.le_add_right _ _).trans (hl.trans ht), fun _ => (Nat.le_add_right _ _).trans (hts.trans ht)⟩

theorem Loaded.actual_edges (B : I.Loaded r μ' CLS nE nT) :
    ∃ END : ℕ, CLS ≤ END ∧ END ≤ I.PB ∧
      Sr2lcEdgesLoc (I.mem μ') I.EDG CLS L.nb END I.inst (I.fam.pv I.π)
        (I.fam.frame I.φ) (I.fam.etup I.φ) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig)) := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  obtain ⟨fin, hf, he, hl⟩ := B.edges
  exact ⟨fin, hf, he.trans hd.hEDGe.le, hl⟩

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Recover the actual edge order, with the representative written by the RAM
scatter. The witnesses below describe tables in memory and do not add steps. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsASMRep_last (tau : ℕ → ℕ) (τ : ℕ) :
    ∀ n, (∃ i < n, tau i = τ) →
      ∃ i < n, tau i = τ ∧ (i : ℤ) = sr2lnkrtTuAsASMCQf0 tau n τ ∧
        ∀ j < n, tau j = τ → j ≤ i := by
  intro n
  induction n with
  | zero => rintro ⟨i, hi, _⟩; omega
  | succ n ih =>
    rintro ⟨k, hk, hτ⟩
    by_cases h : tau n = τ
    · exact ⟨n, by omega, h, by simp [sr2lnkrtTuAsASMCQf0, sr2lnkrtTuSvC, h], fun _ h _ => by omega⟩
    · have hkn : k < n := by
        have : k ≠ n := by rintro rfl; contradiction
        omega
      obtain ⟨i, hi, he, hv, hl⟩ := ih ⟨k, hkn, hτ⟩
      refine ⟨i, by omega, he, ?_, ?_⟩
      · simpa only [sr2lnkrtTuAsASMCQf0, sr2lnkrtTuSvC, if_neg h] using hv
      · intro j hj ha
        have : j ≠ n := by rintro rfl; contradiction
        exact hl j (by omega) ha

namespace Sr2lnkrtTuAsASMCase
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def label (I : Sr2lnkrtTuAsASMCase A) : Sr2ltmLab I.numR I.numJ I.fam.nPv :=
  sr2lnktLab (sr2lnkreΓ hk hL nc om η I.N I.es) (sr2lnksT L nc η I.N I.es)
    ((sr2lnkreZ hk hL nc om η I.N I.es).fp (sr2lnksT L nc η I.N I.es) I.φ)
    (sr2lnkreY hk hL nc om η I.N I.es I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP

structure EdgeData (I : Sr2lnkrtTuAsASMCase A) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) where
  fin : ℕ
  hCLS : CLS ≤ fin
  i_hEND : fin ≤ I.PB
  i_Loc : Sr2lcEdgesLoc (I.mem μ') I.EDG CLS L.nb fin I.inst (I.fam.pv I.π)
      (I.fam.frame I.φ) I.label.etup ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig))
  lst : List (Sr2lcEdge I.numR I.numJ I.fam.nPv)
  i_hLst : Sr2lnkrtTuAsASMT5Lst (I.mem μ') I.EDG I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.label.etup lst
  xq : ℕ → Sr2lcEdge I.numR I.numJ I.fam.nPv
  i_hxq : ∀ q < lst.length, lst[q]? = some (xq q)
  i_hxqmem : ∀ q, xq q ∈ lst
  hlen : lst.length = nE
  nT_eq : I.label.nT = nT
  i_hLab : ∀ x ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ), I.label.etup x < nT
  hhas : ∀ τ < nT, ∃ i < nE, I.label.etup (xq i) = τ

variable {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem Loaded.edgeData (B : I.Loaded r μ' CLS nE nT) (hpos : 0 < nE) :
    Nonempty (EdgeData I μ' CLS nE nT) := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  obtain ⟨fin, hf, he, loc⟩ := B.actual_edges
  obtain ⟨lst, hl⟩ := sr2lnkrtTuAsASMT5_lst_of_at (loc _ (fun _ _ _ => rfl))
  have hlen : lst.length = nE := by
    have hv := hl.2.2.1.symm.trans hd.hE
    exact_mod_cast hv
  have h0 : 0 < lst.length := hlen.symm ▸ hpos
  let xq := fun i => lst.getD i lst[0]
  have hx : ∀ i (hi : i < lst.length), xq i = lst[i] :=
    fun i hi => List.getD_eq_getElem _ _ hi
  have hxq : ∀ i < lst.length, lst[i]? = some (xq i) := by
    intro i hi
    rw [hx i hi, List.getElem?_eq_getElem hi]
  have hxmem : ∀ i, xq i ∈ lst := by
    intro i
    by_cases hi : i < lst.length
    · rw [hx i hi]
      exact List.getElem_mem hi
    · simp only [xq, List.getD, List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
      exact List.getElem_mem h0
  have hnt : I.label.nT = nT := by
    rw [hd.hnT, List.length_map]
    exact (sr2ltm_len I.inst (I.fam.pv I.π) (I.fam.frame I.φ) (Sr2lcRd.ofCsr I.csr) sr2lcξ0 I.label I.nP).symm
  refine ⟨⟨fin, hf, he, loc, lst, hl, xq, hxq, hxmem, hlen, hnt, ?_, ?_⟩⟩
  · intro x hx'
    rw [← hnt]
    unfold label
    exact (sr2lnkt_etup (nP := I.nP) _ _ _ _ I.inst (I.fam.pv I.π) 0 (L.np - 1) (I.fam.frame I.φ) hx').1
  · intro τ hτ
    rw [← hnt] at hτ
    unfold label at hτ
    obtain ⟨x, hx', ht⟩ := sr2lnkrtTuAsP_has _ _ _ _ _ _ _ _ _ _ hτ
    have hm : x ∈ lst := List.mem_toFinset.mp (hl.2.1.symm ▸ hx')
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    exact ⟨i, hlen ▸ hi, by rw [hx i hi]; exact ht⟩

namespace EdgeData
variable (U : EdgeData I μ' CLS nE nT)

def tau (i : ℕ) := I.label.etup (U.xq i)
def qf (τ : ℕ) := if τ < nT then (sr2lnkrtTuAsASMCQf0 U.tau nE τ).toNat else 0

theorem hxqE (i : ℕ) : U.xq i ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ) := by
  rw [← U.i_hLst.2.1]
  exact List.mem_toFinset.mpr (U.i_hxqmem i)

theorem hxqT (i : ℕ) : U.tau i < nT := U.i_hLab _ (U.hxqE i)
include U
theorem hnT1 : 1 ≤ nT := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (U.hxqT 0))
theorem r4_h1J : 1 ≤ I.numJ := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (U.xq 0).2.1.isLt)


theorem last_write (τ : ℕ) (hτ : τ < nT) :
    U.qf τ < nE ∧ U.tau (U.qf τ) = τ ∧ (U.qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 U.tau nE τ ∧
      ∀ i < nE, U.tau i = τ → i ≤ U.qf τ := by
  obtain ⟨i, hi, he, hv, hl⟩ := sr2lnkrtTuAsASMRep_last U.tau τ nE (U.hhas τ hτ)
  rw [qf, if_pos hτ, ← hv, Int.toNat_natCast]
  exact ⟨hi, he, rfl, hl⟩

theorem qf_zero (τ : ℕ) (hτ : nT ≤ τ) : U.qf τ = 0 := by simp [qf, not_lt.mpr hτ]

theorem r4_hqf (τ : ℕ) : U.qf τ ≤ nE := by
  by_cases ht : τ < nT
  · exact (U.last_write τ ht).1.le
  · exact (U.qf_zero τ (Nat.le_of_not_gt ht)).le.trans (Nat.zero_le _)

theorem qf_unique {q : ℕ → ℕ} (hc : ∀ τ < nT, (q τ : ℤ) = sr2lnkrtTuAsASMCQf0 U.tau nE τ)
    (hz : ∀ τ, nT ≤ τ → q τ = 0) : q = U.qf := by
  funext τ
  by_cases ht : τ < nT
  · exact_mod_cast ((hc τ ht).trans (U.last_write τ ht).2.2.1.symm)
  · exact (hz τ (Nat.le_of_not_gt ht)).trans (U.qf_zero τ (Nat.le_of_not_gt ht)).symm

theorem i_hqf (τ : ℕ) (hτ : τ < nT) : ∃ x, U.lst[U.qf τ]? = some x ∧ I.label.etup x = τ := by
  obtain ⟨hi, he, _⟩ := U.last_write τ hτ
  exact ⟨U.xq _, U.i_hxq _ (hi.trans_le U.hlen.symm.le), he⟩


end EdgeData
end
end Sr2lnkrtTuAsASMCase
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! The physical pool width is strictly less than the virtual width in this
construction. Index edges by the virtual pool. Keep the input pool and the
result tuple width unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def steps (I : Sr2lnkrtTuAsASMCase A) := sr2lnksT L nc η I.N I.es
def geo (I : Sr2lnkrtTuAsASMCase A) := sr2lnkreΓ hk hL nc om η I.N I.es
def split (I : Sr2lnkrtTuAsASMCase A) := sr2lnkreZ hk hL nc om η I.N I.es
def PA (I : Sr2lnkrtTuAsASMCase A) := I.geo.PA I.steps

variable {I : Sr2lnkrtTuAsASMCase A}
theorem Ok.nP_lt_PA (H : I.Ok) (hnc : 0 < nc) (hη : 0 ≤ η) : I.nP < I.PA :=
  sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη H.pre.dom
    (sr2lnkq_Lr hk hL nc hη H.hNall.2.1) om H.pre.pool.2.2.2.2.2.1

theorem Ok.nPv_eq (H : I.Ok) (hnc : 0 < nc) (hη : 0 ≤ η) : I.fam.nPv = I.PA :=
  max_eq_right (H.nP_lt_PA hnc hη).le


theorem Ok.hOK (H : I.Ok) (hnc : 0 < nc) (hη : 0 ≤ η) :
    Sr2ltmLabOK I.inst (I.fam.pv I.π) (I.fam.frame I.φ) I.label :=
  sr2lnkti_lab_ok hk hL nc hnc om hη H.hNall.2.1 H.pre.dom I.inst I.π H.pre.pool.2.2.2.2.2.1
    H.pre.pool.2.1 I.φ

theorem hXdep (I : Sr2lnkrtTuAsASMCase A) :
    ∀ x ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ),
    ∀ y ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ),
    I.label.etup x = I.label.etup y → x.1 = y.1 → x.2.1 = y.2.1 →
      I.label.erow x = I.label.erow y ∧ I.label.ename x = I.label.ename y :=
  sr2lnkrtTuAsWP7d_dep (Γ := I.geo) I.steps (I.split.fp I.steps I.φ)
    (sr2lnkreY hk hL nc om η I.N I.es I.φ) I.inst (I.fam.pv I.π) (I.fam.frame I.φ) 0 (L.np - 1) I.nP

theorem split_ok (I : Sr2lnkrtTuAsASMCase A) :
    ∀ g, I.split.hi g ≤ I.geo.tg g ∧ I.split.yi g ≤ I.geo.ch g :=
  fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η I.N I.es om g

theorem nI_eq (I : Sr2lnkrtTuAsASMCase A) :
    I.split.nTag I.steps / I.split.nFam I.steps = sr2lnktNI I.split I.steps :=
  sr2lnkrpd_nI I.split I.split_ok I.steps

theorem nI_pos (I : Sr2lnkrtTuAsASMCase A) :
    0 < I.split.nTag I.steps / I.split.nFam I.steps := by
  rw [I.nI_eq]
  unfold sr2lnktNI
  exact sr2lnkl_bs_prod_pos (sr2lnklR_pos _ _)

theorem nMK_eq (I : Sr2lnkrtTuAsASMCase A) :
    I.split.nFam I.steps * (I.split.nTag I.steps / I.split.nFam I.steps) = I.split.nTag I.steps := by
  rw [I.nI_eq]
  exact (sr2lnkrpd_nTag_eq I.split I.split_ok I.steps).symm

variable {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
theorem EdgeData.hXall (U : EdgeData I μ' CLS nE nT) :
    ∀ x ∈ sr2lcEdges I.inst (I.fam.pv I.π) (I.fam.frame I.φ), ∃ i < nE, U.xq i = x := by
  intro x hx
  rw [← U.i_hLst.2.1, List.mem_toFinset] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, hi.trans_le U.hlen.le, Option.some.inj ((U.i_hxq _ hi).symm.trans (List.getElem?_eq_getElem hi))⟩

theorem Loaded.virtual_pool (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) :
    ∀ j : Fin I.numJ, I.mem μ' (I.POOL + j.val) = (((I.fam.pv I.π) j).val : ℤ) :=
  B.i_hPoolIn H

theorem Loaded.hlr (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) : Sr2lkrtLR (B.csr1 H) :=
  sr2lnkrtTuAsWP7d_hlr (B.i_Room H)

/-- The output in ASMEIn has the physical pool width. Memory preservation
is transitive through the actual loader run. -/
theorem Loaded.hRp (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) :
    ∀ (v : ℤ) (μ'' : ℕ → ℤ), (∃ e : ℕ, v = (e : ℤ) ∧ I.TUP ≤ e ∧ e ≤ I.PB ∧
      Sr2TupMemLoc μ'' I.TUP e (sr2ltmTups I.inst (I.fam.pv I.π) (I.fam.frame I.φ)
        (Sr2lcRd.ofCsr (B.csr1 H)) I.ξ I.label I.nP) ∧
      ∀ a < I.TUP, μ'' a = I.mem μ' a) → I.post v μ'' := by
  rintro v μ'' ⟨e, hv, he, hb, hm, hlow⟩
  exact ⟨e, hv, he, hb, hm, fun a ha => (hlow a ha).trans (B.hlow a ha)⟩

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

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


/-! Three bounds have different roles. Zb is the count used in time estimates.
Zfront is the precise ASMR1BRes value. Ztail pays both the decoder and count
inequalities without entering the multiplicative cost bound. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsASMWide_big {C C4 : ℝ} {N : ℕ} {E : ℚ}
    (h4 : 0 ≤ C4) (hle : C4 ≤ C) (hN : 1 ≤ N) :
    16 * sr2lcPow C4 1 N E ≤
      ((4 * (sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) : ℕ) : ℝ) := by
  have hL := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hY := (sr2lnkrtTuAsTP5_logY hN).1
  have hZ : (9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := Nat.le_ceil _
  unfold sr2lcPow
  rw [pow_one]
  push_cast
  calc
    _ = 4 * ((4 * C4 * (N : ℝ) ^ (E : ℝ)) * (Real.log N + 1)) := by ring
    _ ≤ 4 * ((sr2lnkrtTuAsTP5Zc C N E : ℝ) * (sr2lnkrtTuAsTP5Y N : ℝ)) := by
      gcongr
      · exact (mul_le_mul_of_nonneg_right (show 4 * C4 ≤ 9 * C + 100 by linarith)
          (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (E : ℝ))).trans hZ

namespace Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def Zfront (I : Sr2lnkrtTuAsASMCase A) := 4 * (I.N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
def Ztail (I : Sr2lnkrtTuAsASMCase A) := max I.Zfront (4 * I.Zb)
def Ywide (I : Sr2lnkrtTuAsASMCase A) := polyBound (sr2lnkrtTuAsWP4eSY L nc η + 2)
  (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) I.ps

theorem front_le (I : Sr2lnkrtTuAsASMCase A) : I.Zfront ≤ I.Ywide := by
  unfold Zfront
  rw [← pow_mul, Nat.mul_comm _ 3]
  exact sr2lnkre_pb_ge_mul (s := sr2lnkrtTuAsWP4eSY L nc η + 2) le_rfl
    ((show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
    (Nat.le_add_left _ _)

theorem tail_le (I : Sr2lnkrtTuAsASMCase A) (hz : I.Zb ≤ I.Y) : I.Ztail ≤ I.Ywide :=
  max_le I.front_le ((Nat.mul_le_mul_left 4 hz).trans
    ((sr2lnkrtTuAsWP4b_pb_mul_const 4 2 (sr2lnkrtTuAsWP4eSY L nc η)
      (sr2lnkrtTuAsWP4eKY L nc η) I.ps (by decide)).trans
      (sr2lnkrtTuAsWP4b_pb_mono I.ps le_rfl (Nat.le_add_right _ _))))

theorem count_le_tail (I : Sr2lnkrtTuAsASMCase A) : I.Zb ≤ I.Ztail :=
  le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) (le_max_right _ _)

variable {I : Sr2lnkrtTuAsASMCase A}
theorem Ok.wide_cells (H : I.Ok) : 2 * I.Ywide ≤ I.lim.space := by
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  have hh : 2 * I.Ywide ≤ polyBound (sr2lnkrtTuAsWP4eS L nc η + 6)
      (sr2lnkrtTuAsASMWideK L nc om η) I.ps :=
    (sr2lnkrtTuAsWP4b_pb_mul_const 2 1 _ _ I.ps (by decide)).trans
      (sr2lnkrtTuAsWP4b_pb_mono I.ps (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega))
  rw [H.hlim]
  unfold D sr2lnkrtTuAsASMSpaceD sr2lnkrtTuAsWP4Need sr2lnkraAdd sr2lnkrtTuAsWP4Own
  exact hh.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))

theorem Ok.wide_word (H : I.Ok) {Z nT : ℕ} (hz : Z ≤ I.Ywide)
    (ht : nT ≤ I.Ywide) (hr : I.numR ≤ I.Ywide) (hj : I.numJ ≤ I.Ywide) :
    ((I.PB + I.D + 4000 * Z : ℕ) : ℤ) ≤ I.lim.word ∧
    ((I.PB + I.D + (Z + nT * (I.numR * I.numJ)) : ℕ) : ℤ) ≤ I.lim.word := by
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  exact sr2lnkrtTuAsASMSpace_word (sY := sr2lnkrtTuAsWP4eSY L nc η + 2)
    (kY := sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) H.hwide
    (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega) le_rfl hz ht hr hj

theorem Ok.front_word (H : I.Ok) : ((I.lim.space + 4000 * I.Zfront : ℕ) : ℤ) ≤ I.lim.word := by
  rw [H.hlim]
  have h1 := sr2lnkrtTuAsWP4e_hs L nc η
  have h2 := sr2lnkrtTuAsWP4e_hk L nc η
  exact (sr2lnkrtTuAsASMSpace_word (sY := sr2lnkrtTuAsWP4eSY L nc η + 2)
    (kY := sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η) H.hwide
    (by omega) (by unfold sr2lnkrtTuAsASMWideK; omega) le_rfl I.front_le
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1

theorem Ok.tail_word (H : I.Ok) {nT : ℕ} (hz : I.Zb ≤ I.Y)
    (ht : nT ≤ I.Zb) (hr : I.numR ≤ I.Zb) (hj : I.numJ ≤ I.Zb) :
    ((I.PB + I.D + 4000 * I.Ztail : ℕ) : ℤ) ≤ I.lim.word ∧
    ((I.PB + I.D + (I.Ztail + nT * (I.numR * I.numJ)) : ℕ) : ℤ) ≤ I.lim.word := by
  have hg := I.count_le_tail.trans (I.tail_le hz)
  exact H.wide_word (I.tail_le hz) (ht.trans hg) (hr.trans hg) (hj.trans hg)

end
end Sr2lnkrtTuAsASMCase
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


/-! Specialize the existing SZ certificate to the concrete positive loader.
The read-only shape uses the virtual width for nInv and the physical width
for the output. The linear time certificate uses its original count Zb. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def cn (I : Sr2lnkrtTuAsASMCase A) (τ : ℕ) : ℕ :=
  let fp := I.split.fp I.steps I.φ
  let Y := sr2lnkreY hk hL nc om η I.N I.es I.φ
  let tr := sr2lnktTr I.geo I.steps fp Y I.inst (I.fam.pv I.π) (I.fam.frame I.φ) τ
  2 ^ (sr2lnktNS I.geo I.steps fp Y tr.1 tr.2.1 tr.2.2.1).card

def shape (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : Sr2lnkrtTuSz :=
  sr2lnkrtTuAsTP17z I.label I.cn nE (I.split.nBlk I.steps) (I.split.nFam I.steps)
    I.numJ I.nP I.PA (I.split.nTag I.steps)

def Tight (I : Sr2lnkrtTuAsASMCase A) (nE : ℕ) : Prop :=
  Sr2lnkrtTuSzTightAll I.N (sr2lnkraE S L η I.N I.es)
    (sr2lnkraE S L η I.N I.es - (S.st (I.es.map (srExchRate I.N))).A - η) (I.shape nE)
    (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6)
    (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7)
    (sr2lnkrtTuFiIB I.label I.label.nT) (sr2lnkrtTuFeRB I.label I.label.nT)
    (sr2lnkrtTuFeSB I.label I.label.nT) I.numR I.numJ I.numI nE
    (I.csr.eOff I.numR) (I.csr.lOff (I.numR * I.numJ)) (I.PA * I.numR)
    (I.geo.nktNPos I.steps) L.nb (sr2lnkrtTuFiIB I.label I.label.nT) I.inst.capA
    (sr2lnkrtTuFiIB I.label I.label.nT)

variable {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}

theorem Loaded.tight (B : I.Loaded r μ' CLS nE nT) (H : I.Ok)
    (hset : Sr2StepSetup S L) (hnc : 0 < nc) (hη : 0 < η)
    (he : η ≤ sr2lnkEmax L) (hom : Sr2lnkxOmOK L nc om) : I.Tight nE := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  have hp : I.PA = max I.nP I.PA := (max_eq_right (H.nP_lt_PA hnc hη.le).le).symm
  rw [hd.hnE]
  exact sr2lnkrtTuAsASMT3_SZ hk hL hset nc om hnc hη he H.hNall.2.1 H.pre
    (Sr2lcRd.ofCsr I.csr) I.φ hom
    (cn := I.cn) (nB := I.split.nBlk I.steps)
    (nI := I.split.nTag I.steps / I.split.nFam I.steps) (nF := I.split.nFam I.steps)
    (nPv := I.PA) (nTg := I.split.nTag I.steps)
    (I.shape _) rfl (fun _ => le_rfl) rfl rfl I.nI_eq hp

theorem EdgeData.totW_pos (U : EdgeData I μ' CLS nE nT) : 1 ≤ (I.shape nE).totW := by
  have h : 0 < I.label.nT := U.nT_eq.symm ▸ U.hnT1
  have hr : 0 < I.label.cR 0 := by
    unfold label sr2lnktLab
    dsimp only
    positivity
  change 1 ≤ ∑ j ∈ Finset.range I.label.nT, I.label.cR j * 1
  exact (show 1 ≤ I.label.cR 0 * 1 by omega).trans
    (Finset.single_le_sum (f := fun j => I.label.cR j * 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h))

structure Counts (I : Sr2lnkrtTuAsASMCase A) (nE nT : ℕ) : Prop where
  c200 : 200 ≤ I.Zb
  nT_le : nT ≤ I.Zb
  nE_le : nE ≤ I.Zb
  nR_le : I.numR ≤ I.Zb
  nJ_le : I.numJ ≤ I.Zb
  nP_le : I.nP ≤ I.Zb
  nPA_le : I.PA ≤ I.Zb
  nF_le : I.split.nFam I.steps ≤ I.Zb
  nTg_le : I.split.nTag I.steps ≤ I.Zb
  nI_le : (I.shape nE).nI ≤ I.Zb
  nMk_le : (I.shape nE).nMK + 1 ≤ I.Zb
  nInv_le : (I.shape nE).nInv + 1 ≤ I.Zb
  inv_ok : (I.numJ / I.nP + 1) * I.PA ≤ max ((I.numJ + 1) * I.numI) (I.shape nE).nInv
  row_cells : sr2lnkrtTuFeRB I.label I.label.nT + 1 ≤ I.Zb
  col_cells : sr2lnkrtTuFeSB I.label I.label.nT + 1 ≤ I.Zb

theorem Tight.counts (T : I.Tight nE) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    I.Counts nE nT := by
  unfold Tight at T
  obtain ⟨c200,cnT1,_,cn9,_,_,_,_,cnR,_,cnJ2,_,_,_,_,_,_,cnWI,_,_,_,cnInv,cnMK,_,cnSE,cnSL,_,_⟩ :=
    sr2lnkrtTuAsTP5_counts H.hNall.2.2.2 (sr2lnkrtTuAsWP4e_E_bounds hset hF hη H.pre.dom).1
      (by positivity) (by positivity) (by positivity) T
  have hpa : I.PA ≤ I.Zb := (Nat.le_mul_of_pos_left I.PA (Nat.succ_pos (I.numJ / I.nP))).trans
    (Nat.le_of_succ_le cnInv)
  have ht : I.split.nTag I.steps ≤ I.Zb := I.nMK_eq.ge.trans (Nat.le_of_succ_le cnMK)
  refine ⟨c200, U.nT_eq.ge.trans (Nat.le_of_succ_le cnT1), ?_,
    (Nat.le_add_right _ 2).trans (Nat.le_of_succ_le cnR), Nat.le_of_succ_le (Nat.le_of_succ_le cnJ2),
    (H.nP_lt_PA hnc hη.le).le.trans hpa, hpa, ?_, ht, ?_, cnMK, cnInv, le_max_right _ _, cnSE, cnSL⟩
  · exact (Nat.le_mul_of_pos_left nE (by decide : 0 < 9)).trans (Nat.le_of_succ_le (cn9 nE le_rfl))
  · exact (Nat.le_mul_of_pos_right _ I.nI_pos).trans (Nat.le_of_succ_le cnMK)
  · exact (Nat.le_mul_of_pos_left _ U.totW_pos).trans (Nat.le_of_succ_le cnWI)

theorem consts (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6 ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 ∧
    24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6 ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 ∧
    4 ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := by
  have h : 1 ≤ (sr2lnkrtTuAsSZIM L nc η : ℝ) := by
    exact_mod_cast (show 1 ≤ sr2lnkrtTuAsSZIM L nc η by unfold sr2lnkrtTuAsSZIM; omega)
  have hh : sr2lnkrtTuAsSZHM L nc η ≤ sr2lnkrtTuAsSZIM L nc η := by
    unfold sr2lnkrtTuAsSZIM
    omega
  have hm : sr2lnkrtTuAsSZM L nc η ≤ sr2lnkrtTuAsSZIM L nc η := by
    have hw := Nat.le_mul_of_pos_left (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)))
      (show 0 < sr2lnkreWn3 L nc by unfold sr2lnkreWn3; omega)
    unfold sr2lnkrtTuAsSZM sr2lnkrtTuAsSZIM sr2lnkrtTuAsSZHM
    omega
  have f : ∀ x : ℕ, x ≤ sr2lnkrtTuAsSZIM L nc η →
      24 * (x : ℝ)^6 ≤ 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 := fun x hx =>
    mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg x) (Nat.cast_le.mpr hx) 6).trans
      (pow_le_pow_right₀ h (by decide : 6 ≤ 7))) (by norm_num)
  exact ⟨f _ hm, f _ hh, by linarith [one_le_pow₀ h (n := 7)]⟩

theorem EdgeData.atoms (U : EdgeData I μ' CLS nE nT) (H : I.Ok) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hη : 0 < η) :
    Sr2lnkrtTuAsASMTAtoms I.N (sr2lnkraE S L η I.N I.es)
      (24 * (sr2lnkrtTuAsSZM L nc η : ℝ)^6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ)^6)
      (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7) I.Ztail I.w (I.shape nE).totW := by
  obtain ⟨h1,h3,h4⟩ := consts L nc η
  obtain ⟨hw, he⟩ := sr2lnkrtTuAsWP5b_wo_le_E hset hF hη H.pre.dom
  refine ⟨H.hNall.2.2.2, by positivity, by positivity, h1, h3, h4, ?_,
    ⟨_, hw, he, H.pre.ord.2⟩, U.totW_pos⟩
  have hc : 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ)^7 ≤ sr2lnkrtTuAsWP4bC L nc η := by
    unfold sr2lnkrtTuAsWP4bC
    exact le_add_of_nonneg_left (by positivity)
  exact (sr2lnkrtTuAsASMWide_big (by positivity) hc H.hNall.2.2.2).trans
    (Nat.cast_le.mpr (le_max_right _ _))

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Obtain the front-end numerical contract directly from the polynomial
atom bounds. Neither the large word budget nor its exponent enters WP6c. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase
open Light
noncomputable section
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

def frontHv (I : Sr2lnkrtTuAsASMCase A) (B0 nE : ℕ) :=
  sr2lnkrtTuLayHv B0 (I.shape nE) I.PB I.steps I.geo.Kc I.FR (I.split.nFam I.steps)
    (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL I.numR

theorem cn_le (I : Sr2lnkrtTuAsASMCase A) (τ : ℕ) : I.cn τ ≤ 2 ^ I.geo.nktNPos I.steps :=
  sr2lnkrtTuAsB4_NS_pow I.geo I.steps (I.split.fp I.steps I.φ)
    (sr2lnkreY hk hL nc om η I.N I.es I.φ) _ _ _

variable {I : Sr2lnkrtTuAsASMCase A} {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT B0 : ℕ}

theorem Ok.frontAt (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η)
    {wm wmV wf : ℕ} {FTl OTl : List ℕ}
    (hw : wm ≤ sr2lnkrfdWm L nc) (hv : wmV ≤ sr2lnkrfdWm L nc) (hf : wf ≤ sr2lnkrfdWm L nc)
    (hFT : FTl.length ≤ L.nb) (hOT : OTl.length ≤ L.nb) :
    Sr2lnkrtTuAsB4At (I.N ^ sr2lnkrtTuAsTSK L nc om η)
      (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc)
      (I.frontHv B0 nE) I.geo.ks
      (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := I.N) (es := I.es))
      (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := I.N) (es := I.es)) wm wmV wf FTl OTl
      (I.shape nE).totW (I.shape nE).totN (I.shape nE).totJ I.numJ I.nP I.PA := by
  have hp : I.PA = max I.nP I.PA := (max_eq_right (H.nP_lt_PA hnc hη.le).le).symm
  have ha : 2 = sr2lnktAO I.geo I.steps I.PA := by
    change 2 = I.PA / I.PA + 1
    rw [Nat.div_self (lt_of_le_of_lt (Nat.zero_le _) (H.nP_lt_PA hnc hη.le))]
  exact sr2lnkrtTuAsASMΛt_B4At L <| sr2lnkrtTuAsTS_at hk hL nc om hnc hη H.hNall.2.1 H.pre I.φ
    (B0 := B0) (P := I.PB) (FR := I.FR) (EDGE := I.EDG) (POOL' := I.POOL) (nE := nE)
    (nB := I.split.nBlk I.steps) (nI := (I.shape nE).nI) (nF := I.split.nFam I.steps)
    (PV := I.geo.PV I.steps) (PA := I.PA) (SL := I.numJ / I.nP + 1) (AO := 2)
    (nPv := I.PA) (nTg := I.split.nTag I.steps) (cn := I.cn)
    hp rfl rfl rfl I.nI_eq rfl rfl rfl ha I.cn_le hw hv hf hFT hOT

theorem Loaded.nE_le (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (hnc : 0 < nc) (hη : 0 < η) :
    nE ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η := by
  have hd := B.header I.q0 I.q0_ok
  unfold Hdr at hd
  have hs := sr2lnkrfd_pk_sz hk hL nc om hnc hη.le H.hNall.2.1 H.pre (nPv := I.fam.nPv) rfl
  exact (sr2lnkrtTuAsTS_nE_le hk hL nc om hnc hη H.hNall.2.1 H.pre hs.hPv hd.hnE.le).trans
    (Nat.pow_le_pow_right H.hNall.2.2.2 (by unfold sr2lnkrtTuAsTSK; omega))

theorem Loaded.frontNum (B : I.Loaded r μ' CLS nE nT) (H : I.Ok) (U : EdgeData I μ' CLS nE nT)
    (hnc : 0 < nc) (hη : 0 < η) {Ds : List Sr2lnkrexE}
    (hep : sr2lnkrtTuChAE B0 (I.shape nE) ≤ I.PB)
    (hd : ∀ e ∈ Ds, 3 + sr2lnkrexDep e ≤ I.D) :
    Sr2lnkrtTuFNum I.lim.word I.lim.space I.Zfront B0 I.PB I.steps I.geo.Kc I.FR
      (I.split.nFam I.steps) (I.split.nBlk I.steps) (I.geo.PV I.steps) I.PA
      (I.numJ / I.nP + 1) 2 I.PA I.EDG I.POOL I.numR I.PB I.D (I.shape nE) Ds := by
  have F := H.frontAt (nE := nE) (B0 := B0) (FTl := []) (OTl := []) hnc hη
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have hE := B.nE_le H hnc hη
  have hp : I.TUP ≤ I.lim.space := (Nat.le_add_right _ _).trans H.i_hPBsp
  have hr : I.FR ≤ I.lim.space := ((Nat.le_add_right _ _).trans H.hfr).trans hp
  have ho : I.POOL ≤ I.lim.space := by
    have := H.pre.pool_below
    omega
  have hl : 23 ≤ I.D := (Nat.le_add_left _ _).trans H.hDpv
  have h3 : ∀ {x}, x ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η → x ≤ I.Zfront :=
    fun hx => sr2lnkrtTuAsB4_le F.one hx
  have hm : ∀ {x}, x ≤ I.N ^ sr2lnkrtTuAsTSK L nc om η → x * (I.shape nE).nW ≤ I.Zfront :=
    fun hx => sr2lnkrtTuAsB4_mul3c F.one hx F.znB
  refine ⟨h3 F.one, H.front_word, H.hlim.ge, hep, hep.trans H.i_hPBsp, H.i_hPBsp, hr,
    B.i_hEDGPB.trans H.i_hPBsp, ho, h3 F.znT, h3 F.znTg, h3 hE, ?_, h3 F.zW, h3 F.zN,
    h3 F.zJ, h3 F.znI, sr2lnkrtTuAsB4_mul2 F.znF F.znI, sr2lnkrtTuAsB4_mul2 F.zSL F.znPv,
    h3 F.zt, h3 F.zKc, h3 F.znF, h3 F.znB, h3 F.zPV, h3 F.zPA, h3 F.zSL, h3 F.zAO, h3 F.znPv,
    h3 F.znR, hm hE, ?_, ?_, sr2lnkrtTuAsB4_mul2 F.znF F.znI, U.hnT1.trans U.nT_eq.ge, hd,
    le_trans (by decide) hl, le_trans (by decide) hl⟩
  · simpa only [one_mul] using hm F.one
  · rw [Nat.mul_comm]; exact hm F.zW
  · rw [Nat.mul_comm]; exact hm F.zN

end
end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsASMCase

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Use the smaller front interval again after filling the two later
tables. The larger interval is restored when handing the result to IB. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill
open Light

variable {PB D B0 C E : ℕ} {Mfr : (ℕ → ℤ) → Prop} {lam nl : Sr2lnkrtTuChATab}
    {μ₁ μ₂ μ₃ μ₄ μ₅ : ℕ → ℤ}

/-- `μ₀` is a logical witness for the unchanged B proof. It is the actual
start memory below C and outside E, with the new table values in [C,E). -/
def saved (Mfr : (ℕ → ℤ) → Prop) (C E : ℕ) (lam nl : Sr2lnkrtTuChATab)
    (μ₀ : ℕ → ℤ) : Prop :=
  (∃ μ₁, Mfr μ₁ ∧ ∀ x, x < C ∨ E ≤ x → μ₀ x = μ₁ x) ∧
  Sr2lnkrtTuChACHolds μ₀ [lam, nl]

def later (C E : ℕ) (t : Sr2lnkrtTuChATab) := C ≤ t.1 ∧ t.1 + t.2.1 ≤ E

theorem first_write {r : ℤ} {hv : List ℕ}
    (hb : E ≤ PB) (hc : B0 + sr2lnkrtTuLayK ≤ C) (he : C ≤ E)
    (hl : later C E lam) (hk : hv.length = sr2lnkrtTuLayK)
    (hx : Sr2lnkrtTuExt PB D B0 C μ₁ μ₂)
    (hw : sr2lnkrtTuKPost PB D lam.1 lam.2.1 B0 hv lam.2.2 μ₂ r μ₃) :
    Sr2lnkrtTuExt PB D B0 E μ₁ μ₃ ∧
    ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < C → μ₃ x = μ₂ x := by
  rcases hl with ⟨ha, hh⟩
  constructor
  · intro x h1 h2
    exact (hw.2.2.2 x h1 (by omega) (by omega)).trans (hx x h1 (by omega))
  · intro x h1 h2
    exact hw.2.2.2 x (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))

theorem join {r s : ℤ} {hv hv' : List ℕ}
    (hb : E ≤ PB) (hc : B0 + sr2lnkrtTuLayK ≤ C)
    (hl : later C E lam) (hn : later C E nl) (hln : lam.1 + lam.2.1 ≤ nl.1)
    (hk : hv.length = sr2lnkrtTuLayK) (hk' : hv'.length = sr2lnkrtTuLayK)
    (hm : Mfr μ₁) (hx : Sr2lnkrtTuExt PB D B0 C μ₁ μ₂)
    (hw : sr2lnkrtTuKPost PB D lam.1 lam.2.1 B0 hv lam.2.2 μ₂ r μ₃)
    (hw' : sr2lnkrtTuKPost PB D nl.1 nl.2.1 B0 hv' nl.2.2 μ₃ s μ₄) :
    (∃ μ₀, saved Mfr C E lam nl μ₀ ∧ Sr2lnkrtTuExt PB D B0 C μ₀ μ₄) ∧
    ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < C → μ₄ x = μ₂ x := by
  have he : C ≤ E := hl.1.trans ((Nat.le_add_right _ _).trans hl.2)
  obtain ⟨hx', hu⟩ := first_write hb hc he hl hk hx hw
  obtain ⟨ha, hlend⟩ := hl
  obtain ⟨han, hnend⟩ := hn
  let μ₀ := fun x => if x < C ∨ E ≤ x then μ₁ x else μ₄ x
  refine ⟨⟨μ₀, ⟨⟨μ₁, hm, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x h
    exact if_pos h
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl <;> intro i hi <;> unfold μ₀ <;> rw [if_neg (by omega)]
    · exact (hw'.2.2.2 _ (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).trans (hw.2.1 i hi)
    · exact hw'.2.1 i hi
  · intro x h1 h2
    unfold μ₀
    split
    · exact (hw'.2.2.2 x h1 (by omega) (by omega)).trans (hx' x h1 (by omega))
    · rfl
  · intro x h1 h2
    exact (hw'.2.2.2 x (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega))).trans (hu x h1 h2)

theorem cells {t : Sr2lnkrtTuChATab}
    (hb : E ≤ PB)
    (hm : saved Mfr C E lam nl μ₁) (hx : Sr2lnkrtTuExt PB D B0 C μ₁ μ₂)
    (ht : t ∈ [lam, nl]) (ha : later C E t) :
    ∀ i < t.2.1, μ₂ (t.1 + i) = (t.2.2 i : ℤ) := by
  intro i hi
  obtain ⟨ha, he⟩ := ha
  exact (hx _ (Or.inl (by omega)) (Or.inr (by omega))).trans (hm.2 t ht i hi)

theorem restore {done : List Sr2lnkrtTuChATab}
    (hb : E ≤ PB) (hc : B0 ≤ C) (he : C ≤ E) (ha : later C E nl)
    (hm : sr2lnkrtTuAsWP8Mt (saved Mfr C E lam nl) PB D B0 C done μ₅) :
    sr2lnkrtTuAsWP8Mt Mfr PB D B0 E (nl :: done) μ₅ := by
  obtain ⟨⟨μ₀, hs, hx⟩, hd⟩ := hm
  obtain ⟨μ₁, h1, h01⟩ := hs.1
  refine ⟨⟨μ₁, h1, fun x h₁ h₂ => (hx x h₁ (by omega)).trans (h01 x (by omega))⟩, ?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|h
  · exact cells hb hs hx (by simp) ha
  · exact hd t h

end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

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


/-! Every cell used by the B chain lies after the transient header
and strictly below the old endpoint C. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

private theorem index_bound {i n j m : ℕ} (hi : i < n) (hj : j < m) :
    i * m + j < n * m := by
  have hu := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hu
  omega

private theorem block_bound {i n j m k : ℕ} (hi : i < n) (hj : j < m) (hk : k < 3) :
    i * (3 * m) + 3 * j + k < 3 * m * n := by
  have hu := Nat.mul_le_mul_right (3 * m) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul, Nat.mul_comm n] at hu
  omega

local macro "front_arith" : tactic =>
  `(tactic| (simp only [sr2lnkrtTuLayHv, sr2lnkrtTuLayH, sr2lnkrtTuLayOW, sr2lnkrtTuLayON,
    sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk,
    sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1,
    sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT,
    sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV,
    sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd, sr2lnkrtTuChAID, sr2lnkrtTuChACR,
    sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAE] <;> omega))

/-- The front tables lie in `[B0 + K, ChAE)`. -/
theorem fin_tabs_bd {B0 : ℕ} {z : Sr2lnkrtTuSz} (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ)
    (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ) :
    ∀ t ∈ sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX,
      B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z := by
  intro t ht
  simp only [sr2lnkrtTuChAFinTabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  (simp only [sr2lnkrtTuLayH, sr2lnkrtTuLayOW, sr2lnkrtTuLayON,
    sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk,
    sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1,
    sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT,
    sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV,
    sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd, sr2lnkrtTuChAID, sr2lnkrtTuChACR,
    sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES, sr2lnkrtTuChAE]; omega)

theorem move {PB D B0 : ℕ} {z : Sr2lnkrtTuSz}
    {P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {h : Sr2lnkrtTuHv} {τ : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
    {μ₀ μ₁ μ₂ μ₄ : ℕ → ℤ}
    (hh : h = sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
    (hm : z.nMK = nF * z.nI) (hw : z.nW = 3 * nB)
    (hp : sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z h τ Q μ₁ μ₂)
    (hx : Sr2lnkrtTuExt PB D B0 (sr2lnkrtTuChAE B0 z) μ₀ μ₄)
    (hu : ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < sr2lnkrtTuChAE B0 z → μ₄ x = μ₂ x) :
    sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z h τ Q μ₀ μ₄ := by
  subst h
  obtain ⟨qf, hqf, hzero, hcalc, ph, hid, hH⟩ := hp
  have hmW : 3 * nB * z.totW = z.nW * z.totW := by rw [hw]
  have hmN : 3 * nB * z.totN = z.nW * z.totN := by rw [hw]
  have ht := ph.lay.2.1
  have hi := ph.lay.2.2
  refine ⟨qf, hqf, hzero, hcalc, { ph with
    ext := hx
    hOW := ?_
    hCR := ?_
    hCN := ?_
    hCJ := ?_
    hON := ?_
    hOJ := ?_
    hREP := ?_
    hCx := ?_
    hCk := ?_
    hCb := ?_
    hCl := ?_
    hCd := ?_
    hCk1 := ?_
    hMKT := ?_
    hMKX := ?_
    hWB := ?_
    hNB := ?_ }, ?_, ?_⟩
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hOW i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCR i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCN i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCJ i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hON i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hOJ i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hREP i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCx i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCk i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCb i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCl i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCd i h)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hCk1 i h)
  · intro i h j hj
    have hb : i * z.nI + j < nF * z.nI := index_bound h hj
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hMKT i h j hj)
  · intro i h j hj
    have hb : i * z.nI + j < nF * z.nI := index_bound h hj
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hMKX i h j hj)
  · intro i h ρ hr β hb k hk
    have hs := ph.offMono (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, ph.offEnd] at hs
    have hb' := block_bound (n := z.totW) (i := sr2lnkrtTuXpV Q.cr (fun _ => 1) i + ρ)
      (m := nB) (by omega) hb hk
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hWB i h ρ hr β hb k hk)
  · intro i h ρ hr β hb k hk
    have hs := ph.noffMono (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, ph.noffEnd] at hs
    have hb' := block_bound (n := z.totN) (i := sr2lnkrtTuXpV Q.cn (fun _ => 1) i + ρ)
      (m := nB) (by omega) hb hk
    exact (hu _ (by front_arith) (by front_arith)).trans (ph.hNB i h ρ hr β hb k hk)
  · intro i h
    exact (hu _ (by front_arith) (by front_arith)).trans (hid i h)
  · intro t ht i hi
    have hb := fin_tabs_bd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t ht
    exact (hu _ (by omega) (by omega)).trans (hH t ht i hi)

/-- These are the only two front tables required by the early NL pass. -/
def inputs (B0 : ℕ) (z : Sr2lnkrtTuSz) (bv : ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  [(sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i), (sr2lnkrtTuLayCb B0 z, z.nT, bv)]

theorem before_nl {PB D B0 : ℕ} {z : Sr2lnkrtTuSz}
    {P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    {h : Sr2lnkrtTuHv} {τ : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
    {μ₁ μ₂ μ₃ : ℕ → ℤ}
    (hh : h = sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
    (hp : sr2lnkrtTuAsASMR1Post PB D B0 (sr2lnkrtTuChAE B0 z) z h τ Q μ₁ μ₂)
    (hu : ∀ x, B0 + sr2lnkrtTuLayK ≤ x → x < sr2lnkrtTuChAE B0 z → μ₃ x = μ₂ x) :
    ∃ qf : ℕ → ℕ, (∀ i < z.nT, qf i < z.nE ∧ τ (qf i) = i) ∧ (∀ i, z.nT ≤ i → qf i = 0) ∧
      (∀ i < z.nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 τ z.nE i) ∧
      Sr2lnkrtTuChACHolds μ₃ (inputs B0 z (Q.bv qf)) := by
  subst h
  obtain ⟨qf, hqf, hzero, hcalc, ph, hid, -⟩ := hp
  refine ⟨qf, hqf, hzero, hcalc, ?_⟩
  intro t ht
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl <;> intro i hi <;> simp only at hi ⊢
  · exact (hu _ (by front_arith) (by front_arith)).trans (hid i (by omega))
  · exact (hu (sr2lnkrtTuLayCb B0 z + i) (by front_arith) (by front_arith)).trans (ph.hCb i hi)

theorem header_le (B0 : ℕ) (z : Sr2lnkrtTuSz) : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE B0 z := by
  front_arith

end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! Derive the B call at the larger endpoint from the two ordinary
fill stages and the old R1 proof at the smaller endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill
open Light

def tags (g : Sr2lnkrtTuHv) (f : ℕ → ℕ) : Sr2lnkrtTuChATab := (g.ex 37, g.nTg, f)
def labels (g : Sr2lnkrtTuHv) (f : ℕ → ℕ) : Sr2lnkrtTuChATab := (labelA g, g.nT, f)

/-- To discharge the former hLμ, read the saved tag table. This works
for all memories in the domain of R1, even if there are multiple valid
front witnesses. -/
theorem tag_cells {PB D B0 C E : ℕ} {Mfr : (ℕ → ℤ) → Prop} {g : Sr2lnkrtTuHv}
    {lam nl : ℕ → ℕ} {μ₁ μ₂ : ℕ → ℤ}
    (hb : E ≤ PB) (ht : g.ex 37 = C) (he : C + g.nTg ≤ E)
    (hm : saved Mfr C E (tags g lam) (labels g nl) μ₁) (hx : Sr2lnkrtTuExt PB D B0 C μ₁ μ₂) :
    ∀ i < g.nTg, μ₂ (g.ex 37 + i) = (lam i : ℤ) :=
  cells hb hm hx (t := tags g lam) (by simp)
    ⟨show C ≤ g.ex 37 by omega, show g.ex 37 + g.nTg ≤ E by omega⟩

/-- `hl` is supplied by GL_lam_meets. `hn` is TL_nl on the front
identity and Cb tables. `hr` is ASMC_hB with the rebased front predicate.
The two scratch writes use the unmodified B-call header. -/
theorem bcall {lim : Limits} {P : Program} {d hT pLam pB TL TN TB T : ℕ}
    {PB D B0 E numJ nP nPv POOL : ℕ} {z : Sr2lnkrtTuSz}
    {P0 t Kc FR nF nB PV PA SL AO EDGE numR : ℕ}
    {h g : Sr2lnkrtTuHv} {τ : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat}
    {lam nl : ℕ → ℕ} {Mfr : (ℕ → ℤ) → Prop} {done : List Sr2lnkrtTuChATab}
    (hh : h = sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
    (hm : z.nMK = nF * z.nI) (hw : z.nW = 3 * nB)
    (hb : E ≤ PB) (hc : g.ex 37 = sr2lnkrtTuChAE B0 z) (he : labelA g + g.nT ≤ E)
    (hd : d < lim.depth) (hw0 : 13 ≤ lim.word)
    (hw1 : (labelA g : ℤ) ≤ lim.word) (hw2 : (idA g : ℤ) ≤ lim.word)
    (hp : P[pB]? = some (body hT pLam))
    (hbare : P[sr2lnkrtTuAsWP1pB hT]? = some (sr2lnkrtTuAsTP15BBody hT))
    (hl : ∀ μ₁, Mfr μ₁ → ∀ μ₂, Sr2lnkrtTuExt PB D B0 E μ₁ μ₂ →
      Meets lim P pLam (d+1) (lamVals g B0 PB) μ₂ TL
        (sr2lnkrtTuKPost PB D (g.ex 37) g.nTg B0 (sr2lnkrtTuHvL g 0 0 0) lam μ₂))
    (hn : ∀ μ₁, Mfr μ₁ → ∀ qf : ℕ → ℕ,
      (∀ i < z.nT, qf i < z.nE ∧ τ (qf i) = i) → (∀ i, z.nT ≤ i → qf i = 0) →
      (∀ i < z.nT, (qf i : ℤ) = sr2lnkrtTuAsASMCQf0 τ z.nE i) →
      Sr2lnkrtTuChAStuff lim P d PB D B0 E μ₁
        ⟨sr2lnkrtTuAsNU1P hT 7, labelA g, g.nT, B0, sr2lnkrtTuHvL g (idA g) g.nT 1, nl, TN⟩
        (inputs B0 z (Q.bv qf)))
    (hr : ∀ μ₄, sr2lnkrtTuAsASMR1Mb
      (saved Mfr (sr2lnkrtTuChAE B0 z) E (tags g lam) (labels g nl))
      PB D B0 (sr2lnkrtTuChAE B0 z) z h τ Q μ₄ → ∀ args,
        Sr2lnkrtTuAsTP12BOk PB B0 z g numJ nP nPv POOL args →
        Meets lim P (sr2lnkrtTuAsWP1pB hT) d args μ₄ TB
          (fun r μ₅ => r = 0 ∧ sr2lnkrtTuAsWP8Mt
            (saved Mfr (sr2lnkrtTuChAE B0 z) E (tags g lam) (labels g nl))
            PB D B0 (sr2lnkrtTuChAE B0 z) done μ₅))
    (ht : 240 + TL + TN + TB ≤ T) :
    ∀ μ₂, sr2lnkrtTuAsASMR1Mb Mfr PB D B0 (sr2lnkrtTuChAE B0 z) z h τ Q μ₂ →
      ∀ args, Sr2lnkrtTuAsTP12BOk PB B0 z g numJ nP nPv POOL args →
      Meets lim P pB d args μ₂ T (fun r μ₅ => r = 0 ∧
        sr2lnkrtTuAsWP8Mt Mfr PB D B0 E (labels g nl :: done) μ₅) := by
  rintro μ₂ ⟨μ₁, hm1, hp2⟩ args ha
  have hx : Sr2lnkrtTuExt PB D B0 (sr2lnkrtTuChAE B0 z) μ₁ μ₂ := by
    obtain ⟨_, _, _, _, ph, _⟩ := hp2
    exact ph.ext
  have hs : g.ex 37 + g.nTg ≤ labelA g := by unfold labelA; omega
  have ha1 : later (sr2lnkrtTuChAE B0 z) E (tags g lam) := by
    simp only [later, tags]; omega
  have ha2 : later (sr2lnkrtTuChAE B0 z) E (labels g nl) := by
    simp only [later, labels]; omega
  have he' : sr2lnkrtTuChAE B0 z ≤ E := by omega
  have hh' := header_le B0 z
  have hx' : Sr2lnkrtTuExt PB D B0 E μ₁ μ₂ := fun x h₁ h₂ => hx x h₁ (by omega)
  refine meets (RN := fun μ₃ => sr2lnkrtTuKPost PB D (labelA g) g.nT B0
    (sr2lnkrtTuHvL g (idA g) g.nT 1) nl μ₃) hd hw0 hw1 hw2 hp hbare ha (hl μ₁ hm1 μ₂ hx') ?_ ?_ ht
  · intro r μ₃ hr₃
    obtain ⟨hx3, hu3⟩ := first_write hb hh' he' ha1 (sr2lnkrtTuHvL_len g 0 0 0) hx hr₃
    obtain ⟨qf, hq, hq0, hcal, hum⟩ := before_nl hh hp2 hu3
    exact (hn μ₁ hm1 qf hq hq0 hcal).1 μ₃ hx3 hum
  · intro r μ₃ hr₃ s μ₄ hs₄ xs hsx
    obtain ⟨⟨μ₀, hs0, hx4⟩, hu4⟩ := join hb hh' ha1 ha2 hs (sr2lnkrtTuHvL_len g 0 0 0)
      (sr2lnkrtTuHvL_len g (idA g) g.nT 1) hm1 hx hr₃ hs₄
    have hr4 := hr μ₄ ⟨μ₀, hs0, move hh hm hw hp2 hx4 hu4⟩ xs hsx
    exact hr4.mono le_rfl fun _ _ h5 => ⟨h5.1, restore hb (by omega) he' ha2 h5.2⟩

end APSPResearch.Modular.SharedRows.Sr2lnkrtTuAsPrefill

end
end
