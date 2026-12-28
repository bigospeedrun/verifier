module

public import Submission.M10
public import Submission.M119
public import Submission.M126
public import Submission.M127
public import Submission.M13
public import Submission.M131
public import Submission.M134
public import Submission.M135
public import Submission.M139
public import Submission.M143
public import Submission.M144
public import Submission.M147
public import Submission.M149
public import Submission.M152
public import Submission.M165
public import Submission.M167
public import Submission.M169
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Nested kind RAM pe: the link of the expression value to `fam.pe` (`ModSr2LayNestedKindRamPeNdB`)

Prefix `sr2lnkrpb`. **`sr2lnkrpb_link`**: the value `sr2lnkreVal 1 (np K + 1) (pair of test values)` of the
glob theorem equals `(sr2lnkraFam ..).pe pre`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrpb_F_congr {f g : ℕ → ℕ × ℕ} : ∀ {n : ℕ}, (∀ i < n, f i = g i) →
    sr2lnkreF f n = sr2lnkreF g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sr2lnkreF]
    rw [sr2lnkrpb_F_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem sr2lnkrpb_Val_congr {D cap n : ℕ} {f g : ℕ → ℕ × ℕ} (h : ∀ i < n, f i = g i) :
    sr2lnkreVal D cap f n = sr2lnkreVal D cap g n := by
  unfold sr2lnkreVal
  rw [sr2lnkrpb_F_congr h]

section Lk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}

local notation "ZZ" => sr2lnkreZ hk hL nc om η N es
local notation "ΓΓ" => sr2lnkreΓ hk hL nc om η N es
local notation "tt" => sr2lnksT L nc η N es

theorem sr2lnkrpb_link (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) (pre : List ℕ)
    (hv : ∀ x ∈ pre, x < sr2lnkwRad L nc) :
    sr2lnkreVal 1 (L.np * sr2lnkesK L + 1)
      (fun i => (sr2lnkrePair
        (sr2lnkreprV (ZZ) tt
          (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
            (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
          L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (L.np - 1) (sr2lnkrewxE S L N es)
          (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
          (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
          (i / sr2lnkesK L) (i % sr2lnkesK L) pre)
        (sr2lnkreprV (ZZ) tt
          (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
            (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
          L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (L.np - 1) (sr2lnkrewxE S L N es)
          (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
          (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
          (i / sr2lnkesK L) (i % sr2lnkesK L) [])))
      (L.np * sr2lnkesK L) =
    (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe pre := by
  have hdom : S.dom (sr2lnksXs N es) := hpre.dom
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om g
  have hrad : sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es = sr2lnkwRad L nc :=
    sr2lnkw_rad_eq
  have hrad0 : 0 < sr2lnkwRad L nc := by
    unfold sr2lnkwRad
    exact Finset.prod_pos fun g _ => Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have e1 : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe pre =
      (sr2lnkesData (ZZ) tt S L N es inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        0 (L.np - 1)).pe ((ZZ).nd tt) (sr2lnkwRad L nc) pre := by
    rw [← hrad]; rfl
  rw [e1]
  rw [sr2lnkrct_pe_eq (ZZ) tt S L N es inst _ 0 (L.np - 1) hrad0 hv (sr2lnkrpd2Etab L nc)
    (sr2lnkrpd2_EAll hk hL nc om η N es)]
  rw [one_mul]
  refine sr2lnkrpb_Val_congr fun i hi => ?_
  have hK : 0 < sr2lnkesK L := by
    rcases Nat.eq_zero_or_pos (sr2lnkesK L) with h | h
    · rw [h] at hi; simp at hi
    · exact h
  have hp : i / sr2lnkesK L < L.np := by rw [Nat.div_lt_iff_lt_mul hK]; exact hi
  have hα : i % sr2lnkesK L < sr2lnkesK L := Nat.mod_lt _ hK
  have hlo : ∀ (r : Fin numR) (j : Fin numJ), (inst.L r j).card =
      (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0) (r.val * numJ + j.val + 1) -
      (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0) (r.val * numJ + j.val) := by
    intro r j
    have hx : r.val * numJ + j.val < numR * numJ := by
      have := Nat.mul_le_mul_right numJ (show r.val + 1 ≤ numR by omega)
      nlinarith [j.isLt]
    have h1 : r.val * numJ + j.val + 1 ≤ numR * numJ := hx
    have h2 : r.val * numJ + j.val ≤ numR * numJ := by omega
    simp only [h1, h2, if_true]
    exact le_antisymm (sr2ct_card_le csr r j) (sr2cpd_slice_le csr hpre.room.lrange r j)
  have hxj : ∀ j : Fin numJ, (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) j.val = (π j).val :=
    fun j => by simp [j.isLt]
  have hRV := sr2lnkrpd2_hRV hk hL nc om hnc hη hN hpre
  have hr : numR / (ΓΓ).PV tt + 1 = 1 := by rw [Nat.div_eq_of_lt hRV]
  have hOB := sr2lnkrpd2_hOB hk hL nc om η N es
  have key : ∀ pre' : List ℕ, (∀ x ∈ pre', x < sr2lnkwRad L nc) →
      sr2lnkreprV (ZZ) tt
        (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
        L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (L.np - 1) (sr2lnkrewxE S L N es)
        (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
        (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
        (i / sr2lnkesK L) (i % sr2lnkesK L) pre' =
      sr2lnkrctA (ZZ) tt S L N es inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        0 (L.np - 1) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc) (i / sr2lnkesK L) (i % sr2lnkesK L) pre' := by
    intro pre' hv'
    rw [sr2lnkrea_A_eq (Y := ZZ) (t := tt) S L N es inst _ hZ 0 (L.np - 1) hv' hp hα hOB]
    unfold sr2lnkreprV
    have h := sr2lnkreaa_A (ZZ) tt S L N es hZ inst
      (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
      (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
      (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) hlo hxj (p := i / sr2lnkesK L) (fun i _ => rfl) (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
            (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc)) L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (L.np - 1) (sr2lnkwRad L nc) (i % sr2lnkesK L) pre'
    rw [hr] at h
    exact h
  rw [key pre hv, key [] (fun x hx => absurd hx List.not_mem_nil)]

end Lk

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
# Nested kind RAM pe: polynomial bounds of the word terms (`ModSr2LayNestedKindRamPeNdC`)

Prefix `sr2lnkrpc`. A small calculus `x ≤ Z^a` (`Z ≥ 128`): sums, products, powers by constants and numerals,
with the degree as a metavariable filled in by `apply`, and the bounds of the word terms of
`sr2lnkrpdWtot`.
-/

namespace APSPResearch.Modular.SharedRows

section PZ

variable {Z : ℕ}

theorem sr2lnkrpc_add (hZ : 128 ≤ Z) {x y a b : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) :
    x + y ≤ Z ^ (max a b + 1) := by
  have h1 : Z ^ a ≤ Z ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : Z ^ b ≤ Z ^ max a b := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]
  have : 2 * Z ^ max a b ≤ Z ^ max a b * Z := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem sr2lnkrpc_mul {x y a b : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) : x * y ≤ Z ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem sr2lnkrpc_pow {x a : ℕ} (m : ℕ) (hx : x ≤ Z ^ a) : x ^ m ≤ Z ^ (a * m) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx m



theorem sr2lnkrpc_reW {n D cap V a e c : ℕ} (hZ : 128 ≤ Z) (hn1 : n + 1 ≤ Z ^ c)
    (hDc : D + cap + 1 ≤ Z ^ e) (hV : V + 1 ≤ Z ^ a) :
    sr2lnkreW n D cap V ≤ Z ^ (e + c + a * (n + 1)) := by
  unfold sr2lnkreW
  have h := sr2lnkrpc_mul (sr2lnkrpc_mul hDc hn1) (sr2lnkrpc_pow (n + 1) hV)
  simpa [Nat.add_assoc] using h

theorem sr2lnkrpc_num (hZ : 128 ≤ Z) {c : ℕ} (hc : c ≤ 128) : c ≤ Z ^ 1 := by
  rw [pow_one]; omega


theorem sr2lnkrpc_mono (hZ : 128 ≤ Z) {x a b : ℕ} (hx : x ≤ Z ^ a) (hab : a ≤ b) : x ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) hab)

end PZ

set_option hygiene false in
/-- Bound a closed polynomial expression in atoms known `≤ Z^k` (the context has `hZ : 128 ≤ Z`). -/
macro "pz_tac" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | (apply sr2lnkrpc_num hZ; decide)
    | apply sr2lnkrpc_add hZ
    | apply sr2lnkrpc_mul))

theorem sr2lnkrpdMx_le_of {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : sr2lnkrpdMx l ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

set_option hygiene false in
/-- `x ≤ Z^D0` from a polynomial bound with a metavariable degree. -/
macro "pz_le" D0:term : tactic =>
  `(tactic| (try simp only [sr2lnkretxM, sr2lnkrexrB, sr2lnkrefkM, sr2lnkreprB, sr2lnkrewnB, sr2lnkrtpV]
             apply sr2lnkrpc_mono hZ (b := $D0) <;> first | (pz_tac; done) | omega))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **Every term of `sr2lnkrpdWtot` is at most `P + Z^D0`** (`D0 = 400 (np K + 1)`): atoms `≤ Z`, addresses `≤ P`. -/
theorem sr2lnkrpc_Wtot {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ)
    (FT FF FI FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (wm t X CH np K OB rad FR TB : ℕ) (pre T : List ℕ)
    (POOL LO nR nJ Lm P XO M E Q r CF Bq QM pOut Z : ℕ) (hZ : 128 ≤ Z)
    (hG : Λ.G ≤ Z ^ 1) (hGe : sr2lnklG ent ≤ Z ^ 1) (hKc : Γ.Kc ≤ Z ^ 1) (hnB : Y.nBlk t ≤ Z ^ 1)
    (hnT : Y.nTag t ≤ Z ^ 1) (hnF : Y.nFam t ≤ Z ^ 1)
    (hBT : (sr2lnkretxBT Y t).prod ≤ Z ^ 1) (hBF : (sr2lnkretxBF Y t).prod ≤ Z ^ 1)
    (hBI : (sr2lnkretxBI Y t).prod ≤ Z ^ 1) (hBA : (sr2lnkrefkBA (Γ := Γ) t).prod ≤ Z ^ 1)
    (hblk : (sr2lnkecBlocks Γ t).length ≤ Z ^ 1) (hPc : sr2lnkbrPc Γ t ≤ Z ^ 1)
    (h2Pc : 2 ^ sr2lnkbrPc Γ t ≤ Z ^ 1) (h2QM : 2 ^ QM ≤ Z ^ 1) (h2E : 2 ^ E ≤ Z ^ 1)
    (h2wm : 2 ^ wm ≤ Z ^ 1) (hpow1 : (TB + 1) ^ (t * Λ.G * Γ.Kc) ≤ Z ^ 1)
    (hpow2 : (TB + 1) ^ (sr2lnkecBlocks Γ t).length ≤ Z ^ 1)
    (hrs : (sr2lnkrtbRs np K (sr2lnklG ent) OB rad).prod ≤ Z ^ 1)
    (hlT : FT.wl.length ≤ Z ^ 1) (hlF : FF.wl.length ≤ Z ^ 1) (hlI : FI.wl.length ≤ Z ^ 1)
    (hlA : FA.wl.length ≤ Z ^ 1) (ht : t ≤ Z ^ 1) (hX : X ≤ Z ^ 1) (hCH : CH ≤ Z ^ 1)
    (hnp : np ≤ Z ^ 1) (hK : K ≤ Z ^ 1) (hOB : OB ≤ Z ^ 1) (hrad : rad ≤ Z ^ 1) (hTB : TB ≤ Z ^ 1)
    (hTl : T.length ≤ Z ^ 1) (hnR : nR ≤ Z ^ 1) (hnJ : nJ ≤ Z ^ 1) (hLm : Lm ≤ Z ^ 1)
    (hXO : XO ≤ Z ^ 1) (hM : M ≤ Z ^ 1) (hE : E ≤ Z ^ 1) (hQ : Q ≤ Z ^ 1) (hr : r ≤ Z ^ 1)
    (hCF : CF ≤ Z ^ 1) (hBq : Bq ≤ Z ^ 1) (hQM : QM ≤ Z ^ 1) (hpOut : pOut ≤ Z ^ 1)
    (hwm : wm ≤ Z ^ 1)
    (hFR : FR + pre.length ≤ P) (hLO : LO ≤ P) (hPOOL : POOL ≤ P) :
    sr2lnkrpdWtot Y FT FF FI FA Λ wm t X CH np K OB rad FR TB pre T POOL LO nR nJ Lm P XO M E Q r
      CF Bq QM pOut ≤ P + Z ^ (400 * (np * K + 1)) := by
  unfold sr2lnkrpdWtot
  apply sr2lnkrpdMx_le_of
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have hD : ∀ y, y ≤ Z ^ (400 * (np * K + 1)) → y ≤ P + Z ^ (400 * (np * K + 1)) :=
    fun y hy => le_trans hy (Nat.le_add_left _ _)
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h : Y.nBlk t * (Y.nTag t + Y.nFam t) + t * Λ.G * Γ.Kc * 2 + Λ.G + rad + np + K + 4 ≤
        Z ^ (400 * (np * K + 1)) := by pz_le (400 * (np * K + 1))
    omega
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h1 : nR * nJ + 2 + Y.nTag t ≤ Z ^ (400 * (np * K + 1)) := by pz_le (400 * (np * K + 1))
    have h2 : nJ + 2 + Y.nTag t ≤ Z ^ (400 * (np * K + 1)) := by pz_le (400 * (np * K + 1))
    have h3 : nR * nJ + nJ + nJ * (nR * Lm) + nR * Lm + nR + Lm + 2 + Y.nTag t ≤ Z ^ (400 * (np * K + 1)) := by
      pz_le (400 * (np * K + 1))
    unfold sr2lnkremsW
    omega
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h : 2 * sr2lnkreprB E Q Q r (nJ * (nR * Lm)) + 1 + (XO + 6 * np) + 15 ≤ Z ^ (400 * (np * K + 1)) := by
      pz_le (400 * (np * K + 1))
    omega
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h : 2 * sr2lnkreprB E (2 ^ QM) Q r (nJ * (nR * Lm)) + 1 + (XO + 6 * np) + 15 ≤ Z ^ (400 * (np * K + 1)) := by
      pz_le (400 * (np * K + 1))
    omega
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h : np * K + K + 1 + XO + 6 * np + 100 ≤ Z ^ (400 * (np * K + 1)) := by pz_le (400 * (np * K + 1))
    omega
  · exact hD _ (by pz_le (400 * (np * K + 1)))
  · have h : (M + 14) + t + Γ.Kc + Y.nTag t + Y.nFam t + Y.nBlk t +
        16 * (Y.nTag t + Y.nFam t + 2) + 2 ^ sr2lnkbrPc Γ t + sr2lnkbrPc Γ t + 1 ≤ Z ^ (400 * (np * K + 1)) := by
      pz_le (400 * (np * K + 1))
    omega
  · have hV : sr2lnkrtpV (Γ := Γ) t X TB E Q r nR nJ Lm QM + 1 + 1 ≤ Z ^ 100 := by pz_le 100
    have hn1 : np * K + 1 ≤ Z ^ 8 := by pz_le 8
    have hDc : 1 + (np * K + 1) + 1 ≤ Z ^ 30 := by pz_le 30
    have h := sr2lnkrpc_reW hZ hn1 hDc hV
    have hZ0 : 0 < Z := by omega
    refine hD _ (h.trans (Nat.pow_le_pow_right hZ0 ?_))
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM pe: arithmetic helpers for the glob instance (`ModSr2LayNestedKindRamPeNdD0`)

Prefix `sr2lnkrpe`. `U = (N+1)(numR+1)(numI+1)(numJ+1)(2^w+1)` (right-associated so that `polyBound s k
[N, numR, numI, numJ, 2^w] = 2^s U^k`), atom bounds `x <= 2^C U^k`, and the length of the block list.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The size of an instance: the product of the parameters plus one. -/
def sr2lnkrpeU (N numR numI numJ w : ℕ) : ℕ :=
  (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))

theorem sr2lnkrpe_polyBound (s k N numR numI numJ w : ℕ) :
    polyBound s k [N, numR, numI, numJ, 2 ^ w] = 2 ^ s * sr2lnkrpeU N numR numI numJ w ^ k := by
  simp [polyBound, sr2lnkrpeU]

section U

variable (N numR numI numJ w : ℕ)

theorem sr2lnkrpeU_N : N + 1 ≤ sr2lnkrpeU N numR numI numJ w := by
  unfold sr2lnkrpeU
  have h1 : 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  exact Nat.le_mul_of_pos_right _ h1

theorem sr2lnkrpeU_pos : 1 ≤ sr2lnkrpeU N numR numI numJ w :=
  le_trans (Nat.succ_pos _) (sr2lnkrpeU_N N numR numI numJ w)

theorem sr2lnkrpeU_R : numR + 1 ≤ sr2lnkrpeU N numR numI numJ w := by
  unfold sr2lnkrpeU
  have h1 : 1 ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have h2 : numR + 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.le_mul_of_pos_right _ h1
  exact le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem sr2lnkrpeU_J : numJ + 1 ≤ sr2lnkrpeU N numR numI numJ w := by
  unfold sr2lnkrpeU
  have h1 : numJ + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : (numJ + 1) * (2 ^ w + 1) ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h3 : (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) ≤
      (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact le_trans (h1.trans (h2.trans h3)) (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) le_rfl)

theorem sr2lnkrpeU_Lm : numR * numJ * 2 ^ w ≤ sr2lnkrpeU N numR numI numJ w := by
  unfold sr2lnkrpeU
  have h1 : numR * numJ * 2 ^ w ≤ (numR + 1) * ((numJ + 1) * (2 ^ w + 1)) := by
    calc numR * numJ * 2 ^ w = numR * (numJ * 2 ^ w) := Nat.mul_assoc _ _ _
      _ ≤ (numR + 1) * ((numJ + 1) * (2 ^ w + 1)) :=
        Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  have h2 : (numR + 1) * ((numJ + 1) * (2 ^ w + 1)) ≤
      (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact le_trans (h1.trans h2) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end U

theorem sr2lnkrpe_log (N : ℕ) : Nat.log2 N + 1 ≤ N + 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have := Nat.log2_lt (n := N) (k := N) (by omega)
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    have := this.2 h2
    omega

/-- A scaled atom is at most `Z`. -/
theorem sr2lnkrpe_atom {x C k c0 k0 U : ℕ} (hU : 1 ≤ U) (h : x ≤ 2 ^ C * U ^ k) (hC : C ≤ c0)
    (hk : k ≤ k0) : x ≤ (2 ^ c0 * U ^ k0) ^ 1 := by
  rw [pow_one]
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hC) (Nat.pow_le_pow_right hU hk))

theorem sr2lnkrpe_const {x c0 U k0 : ℕ} (hU : 1 ≤ U) (hx : x ≤ c0) : x ≤ (2 ^ c0 * U ^ k0) ^ 1 := by
  rw [pow_one]
  have h1 : x ≤ 2 ^ c0 := (Nat.lt_two_pow_self (n := x)).le.trans (Nat.pow_le_pow_right (by norm_num) hx)
  exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hU))

theorem sr2lnkrpe_scale {x C k U : ℕ} (h : x ≤ C * U ^ k) : x ≤ 2 ^ C * U ^ k :=
  h.trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le)

theorem sr2lnkrpe_pow_base {m y : ℕ} : (m + 1) ^ y ≤ 2 ^ ((m + 1) * y) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := m + 1)).le y


section Blk

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnkrpe_blocks_len (t : ℕ) :
    (sr2lnkecBlocks Γ t).length ≤ t * sr2lnklG ent * Γ.Kc := by
  have hsub : (sr2lnkecBlocks Γ t).toFinset ⊆ range t ×ˢ (range (sr2lnklG ent) ×ˢ range Γ.Kc) := by
    intro β hβ
    rw [List.mem_toFinset, sr2lnkec_mem_blocks] at hβ
    obtain ⟨h1, h2, h3⟩ := hβ
    simp only [mem_product, mem_range]
    exact ⟨h1, h2, lt_of_lt_of_le h3 (Γ.ks_le _)⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (sr2lnkec_blocks_nodup Γ t)] at this
  simpa [Finset.card_product, mul_assoc] using this

end Blk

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
# Nested kind RAM pe: the glob theorem at the instance (`ModSr2LayNestedKindRamPeNdD`)

Prefix `sr2lnkrpe`. **`sr2lnkrp_glob_inst`** (statement fixed): the glob theorem `sr2lnkrpd_glob` with every
program constant chosen as in `PeCs`/`NdA`/`NdB`, every pure hypothesis discharged, and the word bound
`hWtot` derived from the room `P + Np + polyBound S K [N, numR, numI, numJ, 2^w] <= space <= word`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Dd

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The (instance-independent) cell table: the reference instance `(0, 0, [])`. -/
noncomputable def sr2lnkrpeT0 : List ℕ :=
  sr2lnkrtbList (sr2lnkreZ hk hL nc om (0 : ℚ) 0 []) L L.np (sr2lnkesK L)
    (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc (0 : ℚ) 0 [])) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)
    (sr2lnkrpd2Etab L nc)

/-- The sum of the program constants that are atoms of the word bound. -/
noncomputable def sr2lnkrpeCK : ℕ :=
  L.nb + L.nb * sr2lnkB L + sr2lnkreWm L nc + (sr2lnkrpeT0 hk hL nc om).length +
    (sr2lnkreFT L nc).wl.length + (sr2lnkreFF L nc).wl.length + (sr2lnkrpdFI L nc).wl.length +
    (sr2lnkreFA L nc).wl.length + sr2lnkrpd2CH L nc + L.np + sr2lnkesK L + sr2lnkrpd2OB L nc +
    sr2lnkwRad L nc + (sr2lnkrpeT0 hk hL nc om).sum + sr2lnkrmX L.nb + sr2lnkrmM L.nb +
    sr2lnkrpd2Bq L nc + 1 + sr2lnkrpd2Ew L

/-- `t G Kc <= c1 (log N + 1)`. -/
noncomputable def sr2lnkrpeC1 (L : Sr2LaySpec) (η : ℚ) : ℕ := sr2lnkvKt L η * L.nb * (L.nb * sr2lnkB L)

/-- `Pc, QM <= cQ (log N + 1)`. -/
noncomputable def sr2lnkrpeCQ (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  L.nb * sr2lnkvKt L η * (L.nb * sr2lnkB L) * sr2lnkrpd2Bq L nc

/-- The constant `c0` of `Z = 2^c0 U^k0`. -/
noncomputable def sr2lnkrpeC0 (η : ℚ) : ℕ :=
  7 + sr2lnkrpeCK hk hL nc om + sr2lnkvKt L η + sr2lnkrpeC1 L η + sr2lnkrpeCQ L nc η +
    ((sr2lnkrpeT0 hk hL nc om).sum + 1) * sr2lnkrpeC1 L η + sr2lnkrpd2Ew L

/-- The exponent `k0` of `Z = 2^c0 U^k0`. -/
noncomputable def sr2lnkrpeK0 (η : ℚ) : ℕ :=
  1 + 2 * sr2lnkvKt L η * sr2lnkwC L nc + sr2lnkrpeCQ L nc η +
    ((sr2lnkrpeT0 hk hL nc om).sum + 1) * sr2lnkrpeC1 L η + sr2lnkrpd2Ew L

/-- The degree. -/
def sr2lnkrpeD (L : Sr2LaySpec) : ℕ := 400 * (L.np * sr2lnkesK L + 1)

/-- **`polyBound` parameters.** `polyBound (sr2lnkrpeS ..) (sr2lnkrpeK ..) [N, numR, numI, numJ, 2^w]
= (2^c0 U^k0)^D`. -/
noncomputable def sr2lnkrpeS (η : ℚ) : ℕ := sr2lnkrpeC0 hk hL nc om η * sr2lnkrpeD L

noncomputable def sr2lnkrpeK (η : ℚ) : ℕ := sr2lnkrpeK0 hk hL nc om η * sr2lnkrpeD L


variable {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "ZZ" => sr2lnkreZ hk hL nc om η N es
local notation "ΓΓ" => sr2lnkreΓ hk hL nc om η N es
local notation "tt" => sr2lnksT L nc η N es

/-- **The glob theorem at the instance.** Constants: `X = sr2lnkrpd2X`, `CH = CF = sr2lnkrpd2CH`,
`OB = sr2lnkrpd2OB`, `rad = sr2lnkwRad`, `QM = sr2lnkrpaQM`, `E = Ew (log2 N + 1)`, `T` = the instance cell table
(equal to `sr2lnkrpeT0` by `sr2lnkrpd2_tbList`). The only size hypothesis is the room `hroom`
(`P + Np + polyBound S K [N, numR, numI, numJ, 2^w] <= space`). -/
theorem sr2lnkrp_glob_inst (hnc : 0 < nc) (hη : 0 < η)
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ ν : ℕ → ℤ}
    (csr : SrListCsr inst μ) {lim : Light.Limits} (π : Fin numJ → Fin nP)
    {POOL SLOTS PB D P FR ℓ : ℕ} (pre : List ℕ) (env0 : List ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS PB)
    (hν : ∀ a, (a < PB ∨ PB + D ≤ a) → ν a = μ a)
    (hseg : Seg ν P (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es))
    (hD : PB + D ≤ P) (hSW : (lim.space : ℤ) ≤ lim.word)
    (hlen : env0.length = ℓ) (hℓ : 18 ≤ ℓ)
    (e1 : env0.getD 1 0 = numR) (e3 : env0.getD 3 0 = numJ) (e9 : env0.getD 9 0 = csr.L_OFF)
    (e12 : env0.getD 12 0 = POOL) (e14 : env0.getD 14 0 = pre.length) (e15 : env0.getD 15 0 = FR)
    (eP : env0.getD (ℓ - 1) 0 = P)
    (hdig : Sr2lcDigitsAt μ FR pre) (hFR : FR + pre.length ≤ PB)
    (hv : ∀ x ∈ pre, x < sr2lnkwRad L nc)
    (hroom : P + sr2lnkrmNp L.nb (6 * L.np) +
      polyBound (sr2lnkrpeS hk hL nc om η) (sr2lnkrpeK hk hL nc om η) [N, numR, numI, numJ, 2 ^ w] ≤ lim.space) :
    Sr2lnkrexG (lim.word : ℤ) lim.space PB D ν
      (sr2lnkrpdE (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc) (sr2lnkreFA L nc)
        (sr2lnkrpdΛ L ℓ) (sr2lnkrpdV ℓ) (sr2lnkrpdG ℓ) (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) L.np (sr2lnkesK L)
        (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)
        (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
        (L.np - 1) (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) ℓ) env0
      (sr2lnkreVal 1 (L.np * sr2lnkesK L + 1)
        (fun i => (sr2lnkrePair
          (sr2lnkreprV (ZZ) tt
            (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
              (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
            L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (L.np - 1) (sr2lnkrewxE S L N es)
            (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
            (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
            (i / sr2lnkesK L) (i % sr2lnkesK L) pre)
          (sr2lnkreprV (ZZ) tt
            (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
              (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
            L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (L.np - 1) (sr2lnkrewxE S L N es)
            (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (fun idx => if idx ≤ numR * numJ then csr.lOff idx else 0)
            (fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0) numR numJ
            (i / sr2lnkesK L) (i % sr2lnkesK L) [])))
        (L.np * sr2lnkesK L))
      (sr2lnkrpdTg (sr2lnkrpdΛ L ℓ).G (ΓΓ).Kc tt ((ZZ).nTag tt) ((ZZ).nFam tt) (sr2lnkbrPc (ΓΓ) tt)
        (sr2lnkrefrT (L.np * sr2lnkesK L) (L.np * sr2lnkesK L + 1)
          (sr2lnkreprT (sr2lnkreprTA (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc)
            (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) tt (sr2lnkrpd2X L nc η N)
            (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc)
            (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
              (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
            numR numJ (sr2lnkrpaQM L nc η N) (sr2lnkrpd2Ew L * (Nat.log2 N + 1)))
            (L.np * sr2lnkesK L))
          (sr2lnkreprT (sr2lnkreprTA (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc) (sr2lnkrpdFI L nc)
            (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc) tt (sr2lnkrpd2X L nc η N)
            (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc)
            (sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
              (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc))
            numR numJ (sr2lnkrpaQM L nc η N) (sr2lnkrpd2Ew L * (Nat.log2 N + 1)))
            (L.np * sr2lnkesK L)))) := by

  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hUN := sr2lnkrpeU_N N numR numI numJ w
  have hU1 := sr2lnkrpeU_pos N numR numI numJ w
  have hUR := sr2lnkrpeU_R N numR numI numJ w
  have hUJ := sr2lnkrpeU_J N numR numI numJ w
  have hULm := sr2lnkrpeU_Lm N numR numI numJ w
  rw [sr2lnkrpe_polyBound] at hroom
  generalize sr2lnkrpeU N numR numI numJ w = U at hUN hU1 hUR hUJ hULm hroom
  obtain ⟨c0, hc0d⟩ : ∃ c0, c0 = sr2lnkrpeC0 hk hL nc om η := ⟨_, rfl⟩
  obtain ⟨k0, hk0d⟩ : ∃ k0, k0 = sr2lnkrpeK0 hk hL nc om η := ⟨_, rfl⟩
  have hcK := (le_refl (sr2lnkrpeC0 hk hL nc om η))
  have hcK' : sr2lnkrpeCK hk hL nc om ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hc7 : 7 ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hcKt : sr2lnkvKt L η ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hcC1 : sr2lnkrpeC1 L η ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hcCQ : sr2lnkrpeCQ L nc η ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hcTB : ((sr2lnkrpeT0 hk hL nc om).sum + 1) * sr2lnkrpeC1 L η ≤ c0 := by
    rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hcEw : sr2lnkrpd2Ew L ≤ c0 := by rw [hc0d]; unfold sr2lnkrpeC0; omega
  have hk1 : 1 ≤ k0 := by rw [hk0d]; unfold sr2lnkrpeK0; omega
  have hkX : 2 * sr2lnkvKt L η * sr2lnkwC L nc ≤ k0 := by rw [hk0d]; unfold sr2lnkrpeK0; omega
  have hkQ : sr2lnkrpeCQ L nc η ≤ k0 := by rw [hk0d]; unfold sr2lnkrpeK0; omega
  have hkTB : ((sr2lnkrpeT0 hk hL nc om).sum + 1) * sr2lnkrpeC1 L η ≤ k0 := by
    rw [hk0d]; unfold sr2lnkrpeK0; omega
  have hkEw : sr2lnkrpd2Ew L ≤ k0 := by rw [hk0d]; unfold sr2lnkrpeK0; omega
  unfold sr2lnkrpeCK at hcK'
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 2 ^ c0 * U ^ k0 := ⟨_, rfl⟩
  have A : ∀ {x C k : ℕ}, x ≤ 2 ^ C * U ^ k → C ≤ c0 → k ≤ k0 → x ≤ Z ^ 1 :=
    fun h hC hk' => by rw [hZd]; exact sr2lnkrpe_atom hU1 h hC hk'
  have K : ∀ {x : ℕ}, x ≤ c0 → x ≤ Z ^ 1 := fun h => by
    rw [hZd]; exact sr2lnkrpe_const hU1 h
  have K2 : ∀ {x C : ℕ}, x ≤ 2 ^ C → C ≤ c0 → x ≤ Z ^ 1 := fun {x C} h hC =>
    A (by simpa using h) hC (Nat.zero_le _)
  have hZ128 : 128 ≤ Z := by
    rw [hZd]
    have h1 : 2 ^ 7 ≤ 2 ^ c0 := Nat.pow_le_pow_right (by norm_num) hc7
    have h2 : 1 ≤ U ^ k0 := Nat.one_le_pow _ _ hU1
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ c0 := h1
      _ ≤ 2 ^ c0 * U ^ k0 := Nat.le_mul_of_pos_right _ h2
  have hZD : Z ^ sr2lnkrpeD L = 2 ^ (sr2lnkrpeS hk hL nc om η) * U ^ (sr2lnkrpeK hk hL nc om η) := by
    rw [hZd, mul_pow, ← pow_mul, ← pow_mul]
    unfold sr2lnkrpeS sr2lnkrpeK
    rw [← hc0d, ← hk0d]
  -- the table
  set T := sr2lnkrtbList (ZZ) L L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
    (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc) with hTd
  have hT : T = sr2lnkrpeT0 hk hL nc om :=
    sr2lnkrpd2_tbList L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η 0 N 0 es [] _ _ _ _ _
  have hTB : ∀ y ∈ T, y ≤ (sr2lnkrpeT0 hk hL nc om).sum := fun y hy => by
    rw [hT] at hy; exact List.le_sum_of_mem hy
  have hTlen : T.length = (sr2lnkrpeT0 hk hL nc om).length := by rw [hT]
  -- instance size bounds
  have ht := sr2lnkrpa_t hk hL nc om hnc hη0 hN hpre
  have hKc := sr2lnkrpa_Kc hk hL nc om hnc hη0 hN hpre
  have hGe : sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) = L.nb := sr2lnks_G _ _ _ _ _ _
  have hlog : sr2lnkvKt L η * (Nat.log2 N + 1) ≤ sr2lnkvKt L η * U :=
    Nat.mul_le_mul_left _ ((sr2lnkrpe_log N).trans hUN)
  have hy1 : tt * L.nb * (ΓΓ).Kc ≤ sr2lnkrpeC1 L η * (Nat.log2 N + 1) := by
    calc tt * L.nb * (ΓΓ).Kc ≤ (sr2lnkvKt L η * (Nat.log2 N + 1)) * L.nb * (L.nb * sr2lnkB L) :=
          Nat.mul_le_mul (Nat.mul_le_mul ht le_rfl) hKc
      _ = sr2lnkrpeC1 L η * (Nat.log2 N + 1) := by unfold sr2lnkrpeC1; ring
  have hy1U : tt * L.nb * (ΓΓ).Kc ≤ sr2lnkrpeC1 L η * U ^ 1 := by
    rw [pow_one]; exact hy1.trans (Nat.mul_le_mul_left _ ((sr2lnkrpe_log N).trans hUN))
  have hQMe : sr2lnkrpaQM L nc η N = sr2lnkrpeCQ L nc η * (Nat.log2 N + 1) := by
    unfold sr2lnkrpaQM sr2lnkrpeCQ; ring
  have hPcb := sr2lnkrpa_Pc' hk hL nc om hnc hη0 hN hpre
  have hXle : sr2lnkrpd2X L nc η N ≤ 2 ^ 0 * U ^ (2 * sr2lnkvKt L η * sr2lnkwC L nc) := by
    rw [pow_zero, one_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hXU : sr2lnkrpd2X L nc η N ≤ Z ^ 1 := A hXle (Nat.zero_le _) hkX
  have hnBl : ∀ {x : ℕ}, x ≤ tt * L.nb * (ΓΓ).Kc → x ≤ Z ^ 1 := fun h =>
    A ((h.trans hy1U).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := _)).le)) hcC1 hk1
  have hpowT : ∀ {y : ℕ}, y ≤ tt * L.nb * (ΓΓ).Kc →
      ((sr2lnkrpeT0 hk hL nc om).sum + 1) ^ y ≤ Z ^ 1 := fun {y} hy => by
    refine A ?_ hcTB hkTB
    refine le_trans sr2lnkrpe_pow_base (sr2lvkpef_pow_le hUN ?_)
    calc ((sr2lnkrpeT0 hk hL nc om).sum + 1) * y
        ≤ ((sr2lnkrpeT0 hk hL nc om).sum + 1) * (sr2lnkrpeC1 L η * (Nat.log2 N + 1)) :=
          Nat.mul_le_mul_left _ (hy.trans hy1)
      _ = _ := by ring
  have hFR' : FR + pre.length ≤ P := by omega
  have hbelow := hpre.room.below
  have hLO : csr.L_OFF ≤ P := by
    have := hbelow csr.L_OFF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_refl _, by omega⟩)))))
    omega
  have hPOOL : POOL ≤ P := by have := hpre.pool_below; omega
  have hPZ : P + Z ^ sr2lnkrpeD L ≤ lim.space := by
    have : P + sr2lnkrmNp L.nb (6 * L.np) + Z ^ sr2lnkrpeD L ≤ lim.space := by rw [hZD]; exact hroom
    omega
  have hPS : P + sr2lnkrmNp L.nb (6 * L.np) ≤ lim.space := by
    have : P + sr2lnkrmNp L.nb (6 * L.np) + Z ^ sr2lnkrpeD L ≤ lim.space := by rw [hZD]; exact hroom
    omega
  have hWtot : (sr2lnkrpdWtot (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      tt (sr2lnkrpd2X L nc η N) (sr2lnkrpd2CH L nc) L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc)
      (sr2lnkwRad L nc) FR (sr2lnkrpeT0 hk hL nc om).sum pre T POOL csr.L_OFF numR numJ
      (numR * numJ * 2 ^ w) P (sr2lnkrmX L.nb) (sr2lnkrmM L.nb)
      (sr2lnkrpd2Ew L * (Nat.log2 N + 1)) (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (sr2lnkrpd2CH L nc)
      (sr2lnkrpd2Bq L nc) (sr2lnkrpaQM L nc η N) (L.np - 1) : ℕ) ≤ lim.word := by
    have hfin : ((P + Z ^ sr2lnkrpeD L : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 hPZ) hSW
    have hmain : (sr2lnkrpdWtot (ZZ) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkreWm L nc)
      tt (sr2lnkrpd2X L nc η N) (sr2lnkrpd2CH L nc) L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc)
      (sr2lnkwRad L nc) FR (sr2lnkrpeT0 hk hL nc om).sum pre T POOL csr.L_OFF numR numJ
      (numR * numJ * 2 ^ w) P (sr2lnkrmX L.nb) (sr2lnkrmM L.nb)
      (sr2lnkrpd2Ew L * (Nat.log2 N + 1)) (2 ^ sr2lnkbrPc (ΓΓ) tt) 1 (sr2lnkrpd2CH L nc)
      (sr2lnkrpd2Bq L nc) (sr2lnkrpaQM L nc η N) (L.np - 1) : ℕ) ≤ P + Z ^ sr2lnkrpeD L := by
      have hrsE : (sr2lnkrtbRs L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)).prod = (sr2lnkrpeT0 hk hL nc om).length := by
        have h : T.length = (sr2lnkrtbRs L.np (sr2lnkesK L) (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es))
          (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)).prod := by rw [hTd]; simp [sr2lnkrtbList]
        rw [← h, hTlen]
      have hBlen : (sr2lnkecBlocks (ΓΓ) tt).length ≤ tt * L.nb * (ΓΓ).Kc := by
        have := sr2lnkrpe_blocks_len (ΓΓ) tt
        rwa [hGe] at this
      have hQMU : sr2lnkrpaQM L nc η N ≤ 2 ^ sr2lnkrpeCQ L nc η * U ^ 1 :=
        sr2lnkrpe_scale (by rw [pow_one, hQMe]; exact Nat.mul_le_mul_left _ ((sr2lnkrpe_log N).trans hUN))
      have hEU : sr2lnkrpd2Ew L * (Nat.log2 N + 1) ≤ 2 ^ sr2lnkrpd2Ew L * U ^ 1 :=
        sr2lnkrpe_scale (by rw [pow_one]; exact Nat.mul_le_mul_left _ ((sr2lnkrpe_log N).trans hUN))
      have h2Pc : 2 ^ sr2lnkbrPc (ΓΓ) tt ≤ Z ^ 1 :=
        A (sr2lvkpef_pow_le hUN (hPcb.trans hQMe.le)) hcCQ hkQ
      refine le_trans (sr2lnkrpc_Wtot (Z := Z) (ZZ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hZ128 ?hG ?hGe ?hKc ?hnB ?hnT ?hnF ?hBT ?hBF ?hBI ?hBA ?hblk ?hPc ?h2Pc ?h2QM ?h2E ?h2wm ?hpow1 ?hpow2 ?hrs ?hlT ?hlF ?hlI ?hlA ?ht ?hX ?hCH ?hnp ?hK ?hOB ?hrad ?hTB ?hTl ?hnR ?hnJ ?hLm ?hXO ?hM ?hE ?hQ ?hr ?hCF ?hBq ?hQM ?hpOut ?hwm ?hFR ?hLO ?hPOOL) ?_

      case hG => exact K (by show L.nb ≤ c0; omega)
      case hGe => exact K (by rw [hGe]; omega)
      case hKc => exact K (hKc.trans (by omega))
      case hnB => exact hnBl (by show tt * sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) * (ΓΓ).Kc ≤ _; rw [hGe])
      case hnT => exact le_trans (sr2lnkrpd2_nTag_le_X hk hL nc om hnc hη0 hN hpre) hXU
      case hnF => exact le_trans (sr2lnkrpd2_hFX hk hL nc om hnc hη0 hN hpre) hXU
      case hBT => exact le_trans (sr2lnkrpa_BT hk hL nc om hnc hη0 hN hpre) hXU
      case hBF => exact le_trans (sr2lnkrpa_BF hk hL nc om hnc hη0 hN hpre) hXU
      case hBI => exact le_trans (sr2lnkrpa_BI hk hL nc om hnc hη0 hN hpre) hXU
      case hBA => exact le_trans (sr2lnkrpa_BA hk hL nc om hnc hη0 hN hpre) hXU
      case hblk => exact hnBl hBlen
      case hPc => exact A (hPcb.trans hQMU) hcCQ hk1
      case h2Pc => exact h2Pc
      case h2QM => exact A (sr2lvkpef_pow_le hUN hQMe.le) hcCQ hkQ
      case h2E => exact A (sr2lvkpef_pow_le hUN le_rfl) hcEw hkEw
      case h2wm => exact K2 le_rfl (by omega)
      case hpow1 => exact hpowT le_rfl
      case hpow2 => exact hpowT hBlen
      case hrs => exact K (hrsE.le.trans (by omega))
      case hlT => exact K (by omega)
      case hlF => exact K (by omega)
      case hlI => exact K (by omega)
      case hlA => exact K (by omega)
      case ht => exact A (sr2lnkrpe_scale (ht.trans (by rw [pow_one]; exact hlog))) hcKt hk1
      case hX => exact hXU
      case hCH => exact K (by omega)
      case hnp => exact K (by omega)
      case hK => exact K (by omega)
      case hOB => exact K (by omega)
      case hrad => exact K (by omega)
      case hTB => exact K (by omega)
      case hTl => exact K (hTlen.le.trans (by omega))
      case hnR => exact A (by rw [pow_zero, one_mul, pow_one]; omega) (Nat.zero_le _) hk1
      case hnJ => exact A (by rw [pow_zero, one_mul, pow_one]; omega) (Nat.zero_le _) hk1
      case hLm => exact A (by rw [pow_zero, one_mul, pow_one]; exact hULm) (Nat.zero_le _) hk1
      case hXO => exact K (by omega)
      case hM => exact K (by omega)
      case hE => exact A hEU hcEw hk1
      case hQ => exact h2Pc
      case hr => exact K (by omega)
      case hCF => exact K (by omega)
      case hBq => exact K (by omega)
      case hQM => exact A hQMU hcCQ hk1
      case hpOut => exact K (by omega)
      case hwm => exact K (by omega)
      case hFR => exact hFR'
      case hLO => exact hLO
      case hPOOL => exact hPOOL
      exact le_rfl
    exact le_trans (Nat.cast_le.2 hmain) hfin

  have hFX := sr2lnkrpd2_hFX hk hL nc om hnc hη0 hN hpre
  have hKc0 := sr2lnkre_Kc_pos hk hL nc hnc om hη0 hN hdom
  exact sr2lnkrpd_glob hk hL nc om hη hdom csr π pre env0 hpre (sr2lnkrpd2X L nc η N)
    (sr2lnkrpd2CH L nc) (sr2lnkrpd2OB L nc) (sr2lnkrpd2CH L nc) (sr2lnkrpd2Bq L nc)
    (sr2lnkrpaQM L nc η N) (sr2lnkrpd2Ew L * (Nat.log2 N + 1)) (sr2lnkrpeT0 hk hL nc om).sum
    (numR * numJ * 2 ^ w) (sr2lnkwRad L nc) T hFX
    (sr2lnkrpd2_hIX hk hL nc om hnc hη0 hN hpre) (sr2lnkrpd2_hOB hk hL nc om η N es)
    (sr2lnkrpd2_hCH hk hL nc om η N es) hTB (sr2lnkrpd2_hxX hk hL nc om hnc hη0 hN hpre)
    (sr2bd2_lOff_le csr) (sr2lnkrpd2_hE hL hdom) (sr2lnkrpd2_hCH hk hL nc om η N es)
    (sr2lnkrpd2_hBq hk hL nc om η N es)
    (fun κ' _ => sr2lnkrpa_QM' hk hL nc om hnc hη0 hN hpre κ') hKc0
    (sr2lnkrpd2_hRV hk hL nc om hnc hη0 hN hpre) hν hseg hD hPS hSW hlen hℓ e1 e3 e9 e12 e14 e15 eP
    hdig hFR hv hWtot

end Dd

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM pe: the reference expression (`ModSr2LayNestedKindRamPeDone2B`)

Prefix `sr2lnkrpe2`.
* `sr2lnkrpe2E hk hL nc om ℓ`: the pe expression of the package body (instance independent; the
  reference instance `(0, 0, [])` and the reference table `sr2lnkrpeT0`).
* `sr2lnkrpe2_E_eq`: at every instance `(η, N, es)`, `sr2lnkrpdE (ZZ) .. (instance table) .. ℓ = sr2lnkrpe2E hk hL nc om ℓ`
  (so the conclusion of `sr2lnkrp_glob_inst` is about `sr2lnkrpe2E`).
-/

namespace APSPResearch.Modular.SharedRows

section B

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The reference expression of the pe. -/
noncomputable def sr2lnkrpe2E (ℓ : ℕ) : Sr2lnkrexE :=
  sr2lnkrpdE (sr2lnkreZ hk hL nc om (0 : ℚ) 0 []) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
    (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkrpdV ℓ) (sr2lnkrpdG ℓ)
    (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc)
    (sr2lnkwRad L nc) (sr2lnkrpeT0 hk hL nc om) (L.np - 1) (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) ℓ

theorem sr2lnkrpe2_E_eq (η : ℚ) (N : ℕ) (es : List ℕ) (ℓ : ℕ) :
    sr2lnkrpdE (sr2lnkreZ hk hL nc om η N es) (sr2lnkreFT L nc) (sr2lnkreFF L nc)
      (sr2lnkrpdFI L nc) (sr2lnkreFA L nc) (sr2lnkrpdΛ L ℓ) (sr2lnkrpdV ℓ) (sr2lnkrpdG ℓ)
      (sr2lnkrpd2CH L nc) (sr2lnkrpd2CH L nc) L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc)
      (sr2lnkwRad L nc)
      (sr2lnkrtbList (sr2lnkreZ hk hL nc om η N es) L L.np (sr2lnkesK L)
        (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)
        (sr2lnkrpd2Etab L nc))
      (L.np - 1) (sr2lnkrmX L.nb) (sr2lnkrmM L.nb) ℓ = sr2lnkrpe2E hk hL nc om ℓ := by
  have h1 := sr2lnkrpd2_tbList L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η 0 N 0 es []
    L.np (sr2lnkesK L) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc) (sr2lnkrpd2Etab L nc)
  unfold sr2lnkrpe2E sr2lnkrpeT0
  rw [h1]
  exact sr2lnkrpd2_E L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η 0 N 0 es [] _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _

end B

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
# Nested kind RAM pe: the `meets` field (`ModSr2LayNestedKindRamPeDone2C`)

Prefix `sr2lnkrpe2`. **`sr2lnkrpe2_meets`**: `Sr2lnkraPeC` for the body `sr2lnkrexBody (18+m) 16 (nl+1)
(nl+2) nl (sr2lnkrpe2E ..)`, `need := sr2lnkrpe2Need L nc η (sr2lnkrpeS ..) (sr2lnkrpeK ..)`,
`T := sr2lnkrptT`, `N0 := 2^(K Bp)`, from `sr2lnkrp_glob_inst`, `sr2lnkrpb_link`, `sr2lnkrpa_time`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section C

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc)

/-- The instance table has the length `sr2lnkrptTL`. -/
theorem sr2lnkrpe2_tab_length (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lnkrtbList (sr2lnkreZ hk hL nc om η N es) L L.np (sr2lnkesK L)
      (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)
      (sr2lnkrpd2Etab L nc)).length = sr2lnkrptTL L nc := by
  unfold sr2lnkrtbList sr2lnkrptTL
  rw [List.length_map, List.length_range, sr2lnks_G]

/-- The arguments of the pe call. -/
theorem sr2lnkrpe2_args {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N POOL SLOTS FR BASE PB : ℕ) (es : List ℕ)
    (pre : List ℕ) :
    let args : List ℤ := sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]
    args.length = 18 + es.length ∧ args.getD 16 0 = (BASE : ℤ) ∧ (∀ a ∈ args, 0 ≤ a) ∧
    (args.map Int.toNat).getD 1 0 = numR ∧ (args.map Int.toNat).getD 3 0 = numJ ∧
    (args.map Int.toNat).getD 9 0 = csr.L_OFF ∧ (args.map Int.toNat).getD 12 0 = POOL ∧
    (args.map Int.toNat).getD 14 0 = pre.length ∧ (args.map Int.toNat).getD 15 0 = FR ∧
    (args.map Int.toNat).getD (18 + es.length - 1) 0 = PB := by
  intro args
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [args, sr2lcArgs, sr2stCsrArgs]; omega
  · simp [args, sr2lcArgs, sr2stCsrArgs, List.getD_eq_getElem?_getD]
  · intro a ha
    simp [args, sr2lcArgs, sr2stCsrArgs] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨e, -, h⟩ | h <;>
      (subst h; positivity)
  on_goal 7 =>
   (have hX : ((sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))).map Int.toNat).length = 18 + es.length - 1 := by
      simp [sr2lcArgs, sr2stCsrArgs]; omega
    have : args.map Int.toNat = (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ),
        (BASE : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))).map Int.toNat ++ [PB] := by
      simp [args]
    rw [this, ← hX]
    simp)
  all_goals simp [args, sr2lcArgs, sr2stCsrArgs, List.getD_eq_getElem?_getD]

set_option maxHeartbeats 4000000 in
/-- **The `meets` of the nested pe.** -/
theorem sr2lnkrpe2_meets {m : ℕ} (har : Sr2Arity S m) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η)
    {Q : Program} {nl i c d : ℕ}
    (hbody : Q[i]? = some (sr2lnkrexBody (18 + m) 16 (nl + 1) (nl + 2) nl
      (sr2lnkrpe2E hk hL nc om (18 + m))))
    (hdiv : Q[nl + 1]? = some srDivNatBody) (hpow : Q[nl + 2]? = some paPow2Body)
    (hlog : Q[nl]? = some srLog2Body)
    (hc : 18 + m + sr2lnkrexDep (sr2lnkrpe2E hk hL nc om (18 + m)) ≤ c) :
    Sr2lnkraPeC S L hk hL nc om η Q i (sr2lnkrmNp L.nb (6 * L.np)) c d
      (sr2lnkraPar L nc η (6 * L.np) (sr2lnkrewxSs L))
      (sr2lnkrpe2Need L nc η (sr2lnkrpeS hk hL nc om η) (sr2lnkrpeK hk hL nc om η))
      (fun N es => sr2lnkrptT hk hL nc om η N es) (2 ^ (sr2lnkK L * sr2lnkBp L nc)) := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hN hpre hlen hlt hdig
    hFR hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨hal, h16, hnn, a1, a3, a9, a12, a14, a15, aP⟩ := sr2lnkrpe2_args csr N POOL SLOTS FR BASE
    (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) es pre (nP := nP)
  obtain ⟨PB, hPB⟩ : ∃ x, x = BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hPB] at hseg hneed a1 a3 a9 a12 a14 a15 aP hal h16 hnn
  rw [← hPB]
  have hBnd : c ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    unfold sr2lkrwBnd
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold sr2lkrwSum; omega))
  obtain ⟨hNw, hNc, hNs, hNd⟩ := hneed
  have hdep := sr2lnkrex_dep_pos (sr2lnkrpe2E hk hL nc om (18 + m))
  obtain ⟨args, hargs⟩ : ∃ a, a = sr2lcArgs csr N nP POOL SLOTS ++
      [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] :=
    ⟨_, rfl⟩
  rw [← hargs] at hal h16 hnn a1 a3 a9 a12 a14 a15 aP ⊢
  have hroom : PB + sr2lnkrmNp L.nb (6 * L.np) +
      polyBound (sr2lnkrpeS hk hL nc om η) (sr2lnkrpeK hk hL nc om η)
        [N, numR, numI, numJ, 2 ^ w] ≤ lim.space :=
    le_trans (Nat.add_le_add_left (sr2lnkrpe2_cells_ge L nc η _ _ _) _) hNc
  have hin : ∀ a, (a < BASE ∨ BASE + (18 + m + sr2lnkrexDep (sr2lnkrpe2E hk hL nc om (18 + m))) ≤ a) →
      sr2lnkrtEdIn BASE args μ a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (by omega)
  have hseg' : Seg (sr2lnkrtEdIn BASE args μ) PB
      (sr2lnkrfPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es) := fun j hj => by
    rw [sr2lnkrtEd_in_out (by omega)]
    exact hseg j hj
  have hrad : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad =
      sr2lnkwRad L nc := sr2lnkw_rad_eq
  have hv : ∀ x ∈ pre, x < sr2lnkwRad L nc := fun x hx => hrad ▸ hlt x hx
  have hnd : FR + pre.length ≤ BASE := by omega
  have hglob := sr2lnkrp_glob_inst hk hL nc om hnc hη hN csr π (PB := BASE) (D := 18 + m +
    sr2lnkrexDep (sr2lnkrpe2E hk hL nc om (18 + m))) (P := PB) (ℓ := 18 + m) (FR := FR)
    (ν := sr2lnkrtEdIn BASE args μ) pre (args.map Int.toNat) hpre hin hseg' (by omega) hNs
    (by simp [hal]; omega) (by omega) a1 a3 a9 a12 a14 a15 (by rw [hm] at aP; exact aP) hdig hnd hv hroom
  rw [sr2lnkrpe2_E_eq] at hglob
  have hlink := sr2lnkrpb_link hk hL nc om hnc hη.le hN hpre pre hv
  have htime := sr2lnkrpa_time hk hL nc om hnc hη.le hN hpre (18 + m)
    (sr2lnkrtbList (sr2lnkreZ hk hL nc om η N es) L L.np (sr2lnkesK L)
      (sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) (sr2lnkrpd2OB L nc) (sr2lnkwRad L nc)
      (sr2lnkrpd2Etab L nc)) (sr2lnkrpe2_tab_length hk hL nc om η N es)
  have hmeets := sr2lnkrex_meets (lim := lim) (P := Q) (dp := dp) (p := i) (na := 18 + m)
    (pb := 16) (iDiv := nl + 1) (iPow := nl + 2) (iLog := nl) (PB := BASE)
    (D := 18 + m + sr2lnkrexDep (sr2lnkrpe2E hk hL nc om (18 + m)))
    (e := sr2lnkrpe2E hk hL nc om (18 + m)) hbody hdiv hpow hlog (args := args) (μ := μ)
    (by rw [hal, hm]) (by omega) h16 le_rfl (by omega) hNs (by
      have h1 : (sr2lnkrpe2Need L nc η (sr2lnkrpeS hk hL nc om η) (sr2lnkrpeK hk hL nc om η)
        (sr2lkrwPs N numR numI numJ w)).depth = 1 := rfl
      omega) hnn hglob.2.1
  refine hmeets.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
  · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_left (hglob.2.2.trans htime) _) _)
      (le_of_eq ?_)
    show _ = sr2lnkrptT hk hL nc om η N es
    unfold sr2lnkrptT
    rw [hm]
    rfl
  · rw [h1, hglob.1, hlink]

end C

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lnkrpe2`. **`sr2lnkra_pe_done : type_of% @sr2lnkra_pe`** from `sr2lnkrpe2_meets`,
`sr2lnkrpe2Need`, `sr2lnkrpc_cost`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The pe package.** -/
theorem sr2lnkra_pe_done : stub_pi% @sr2lnkra_pe.stmt := by
  intro S L hk hL hset m har hF hlam hbd nc hnc om
  exact ⟨{
    nX := fun _ => 6 * L.np
    ssX := fun _ => sr2lnkrewxSs L
    hX := fun _ => sr2lnkrewx_ok L
    body := fun _ nl _ _ => sr2lnkrexBody (18 + m) 16 (nl + 1) (nl + 2) nl
      (sr2lnkrpe2E hk hL nc om (18 + m))
    H := fun _ _ _ _ => []
    T := fun η N es => sr2lnkrptT hk hL nc om η N es
    need := fun η => sr2lnkrpe2Need L nc η (sr2lnkrpeS hk hL nc om η) (sr2lnkrpeK hk hL nc om η)
    hneed := fun η _ => sr2lnkrpe2_need_poly L nc η _ _
    hveng := fun η ps => sr2lnkrpe2_hveng L nc η _ _ ps
    c0 := fun _ => 18 + m + sr2lnkrexDep (sr2lnkrpe2E hk hL nc om (18 + m))
    N0 := fun _ => 2 ^ (sr2lnkK L * sr2lnkBp L nc)
    cost := sr2lnkrpc_cost hk hL hset har hnc om
    meets := fun η Q nl i hb hη hηm hat c d hc =>
      sr2lnkrpe2_meets hk hL nc om har hnc hη hat.2.2.2.1 hat.2.1 hat.2.2.1 hat.1 hc }⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the root layout (`ModSr2HubPlanLay`)

The root layout `sr2hplLay τ M n dXb dZb` has one
base type `τ` (built by the affine recipe from `srCert2Primary.aff`, `fac = .sparse a 1`),
`nB = ⌊(log₂ n + M)/M⌋` blocks of `M` bits (`log₂ n + 1 ≤ M·nB ≤ log₂ n + M`),
`t = max 1 (nB / Kc)` with `Kc = 10⁹·sr2hbMenuG M`, and hidden digits `dX = nB·dXb`, `dZ = nB·dZb`.

* `sr2hpl_nB`: the block-count window;
* `sr2hpl_nseed_le`: `#seeds ≤ sr2hbMenuG M` when `nO ≤ M`, `ap + tp ≤ M`, `M ≥ 10`;
* `sr2hpl_grp_le`: at most `#seeds` refined groups; `sr2hpl_sum_blks`: group sizes sum to `nB`;
* **`sr2hpl_ent`**: the frame's entry `sr2lagEnt lay M φ` is `sr2hbRootEnt M ks` with the
  `Sel.OK.ent` side conditions (so it lies in `sr2hbRootMenu M`, `sr2hpl_ent_mem`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The layout -/

/-- **Width block length** of the root (F1): `bw = M − ⌊M/10^93⌋`. The root's widths and its
block count use `bw`; the template (entry, dims, price) uses `M`. -/
def sr2hplBw (M : ℕ) : ℕ := M - M / 10 ^ 93

/-- Number of root blocks, counted in `bw`-bit blocks (F1): `bw·nB ∈ [log₂ n + 1, log₂ n + bw]`. -/
def sr2hplNB (M n : ℕ) : ℕ := (Nat.log2 n + sr2hplBw M) / sr2hplBw M

/-- Group-count divisor `Kc = 2·10⁹·G(M)` (F1: doubled, so the grouping slack is `≤ nB/(2·10⁹)`). -/
def sr2hplKc (M : ℕ) : ℕ := 2 * 10 ^ 92 * sr2hbMenuG M

/-- Repetitions `t = max 1 (nB / Kc)`. -/
def sr2hplT (M n : ℕ) : ℕ := max 1 (sr2hplNB M n / sr2hplKc M)

/-- **The root layout** of base type `τ`. -/
def sr2hplLay (τ : Sr2lakTy) (M n dXb dZb : ℕ) : Sr2lakLay where
  nTy := 1
  tys := fun _ => τ
  nB := sr2hplNB M n
  blkTy := fun _ => 0
  t := sr2hplT M n
  dX := sr2hplNB M n * dXb
  dZ := sr2hplNB M n * dZb

theorem sr2hpl_bw_le (M : ℕ) : sr2hplBw M ≤ M := Nat.sub_le _ _

theorem sr2hpl_bw_pos {M : ℕ} (hM : 0 < M) : 0 < sr2hplBw M := by
  unfold sr2hplBw
  have : M / 10 ^ 93 < M := Nat.div_lt_self hM (by norm_num)
  omega

/-- `M − bw = ⌊M/10^93⌋`. -/
theorem sr2hpl_bw_gap (M : ℕ) : M - sr2hplBw M = M / 10 ^ 93 := by
  unfold sr2hplBw; have := Nat.div_le_self M (10 ^ 93); omega

/-- `(10^93 − 1)·M ≤ 10^93·bw`. -/
theorem sr2hpl_bw_ge_fine (M : ℕ) : (10 ^ 93 - 1) * M ≤ 10 ^ 93 * sr2hplBw M := by
  unfold sr2hplBw
  have h1 := Nat.div_add_mod M (10 ^ 93)
  have h2 := Nat.div_le_self M (10 ^ 93)
  omega

/-- `(10^10 − 1)·M ≤ 10^10·bw`. -/
theorem sr2hpl_bw_ge (M : ℕ) : (10 ^ 10 - 1) * M ≤ 10 ^ 10 * sr2hplBw M := by
  have := sr2hpl_bw_ge_fine M
  omega

/-- **The block-count window** (F1, `bw`-bit blocks): `log₂ n + 1 ≤ bw·nB ≤ log₂ n + bw`. -/
theorem sr2hpl_nB {M : ℕ} (hM : 0 < M) (n : ℕ) :
    Nat.log2 n + 1 ≤ sr2hplBw M * sr2hplNB M n ∧
      sr2hplBw M * sr2hplNB M n ≤ Nat.log2 n + sr2hplBw M := by
  have hb := sr2hpl_bw_pos hM
  unfold sr2hplNB
  have h1 := Nat.div_add_mod (Nat.log2 n + sr2hplBw M) (sr2hplBw M)
  have h2 := Nat.mod_lt (Nat.log2 n + sr2hplBw M) hb
  constructor <;> omega

/-- The window in `M` (lower side): `log₂ n + 1 ≤ M·nB`. -/
theorem sr2hpl_nB_M {M : ℕ} (hM : 0 < M) (n : ℕ) : Nat.log2 n + 1 ≤ M * sr2hplNB M n :=
  (sr2hpl_nB hM n).1.trans (Nat.mul_le_mul_right _ (sr2hpl_bw_le M))

/-- The window in `M` (upper side): `(10^10 − 1)·M·nB ≤ 10^10·(log₂ n + M)`. -/
theorem sr2hpl_nB_M_le {M : ℕ} (hM : 0 < M) (n : ℕ) :
    (10 ^ 10 - 1) * (M * sr2hplNB M n) ≤ 10 ^ 10 * (Nat.log2 n + M) := by
  have h := (sr2hpl_nB hM n).2
  have hg := sr2hpl_bw_ge M
  calc (10 ^ 10 - 1) * (M * sr2hplNB M n) = ((10 ^ 10 - 1) * M) * sr2hplNB M n := by ring
    _ ≤ (10 ^ 10 * sr2hplBw M) * sr2hplNB M n := Nat.mul_le_mul_right _ hg
    _ = 10 ^ 10 * (sr2hplBw M * sr2hplNB M n) := by ring
    _ ≤ 10 ^ 10 * (Nat.log2 n + sr2hplBw M) := Nat.mul_le_mul_left _ h
    _ ≤ 10 ^ 10 * (Nat.log2 n + M) := Nat.mul_le_mul_left _ (by have := sr2hpl_bw_le M; omega)

/-- `bw·nB ≤ log₂ n + M`. -/
theorem sr2hpl_nB_bw_le {M : ℕ} (hM : 0 < M) (n : ℕ) :
    sr2hplBw M * sr2hplNB M n ≤ Nat.log2 n + M :=
  (sr2hpl_nB hM n).2.trans (by have := sr2hpl_bw_le M; omega)

theorem sr2hpl_nB_pos {M : ℕ} (hM : 0 < M) (n : ℕ) : 1 ≤ sr2hplNB M n := by
  have := (sr2hpl_nB hM n).1
  rcases Nat.eq_zero_or_pos (sr2hplNB M n) with h | h
  · rw [h] at this; omega
  · exact h

/-- `nB ≤ log₂ n + 1`. -/
theorem sr2hpl_nB_le_log {M : ℕ} (hM : 0 < M) (n : ℕ) : sr2hplNB M n ≤ Nat.log2 n + 1 := by
  have h := (sr2hpl_nB hM n).2
  have hb := sr2hpl_bw_pos hM
  by_contra hc
  rw [not_le] at hc
  have : sr2hplBw M * (Nat.log2 n + 2) ≤ sr2hplBw M * sr2hplNB M n := Nat.mul_le_mul_left _ hc
  nlinarith

theorem sr2hpl_Kc_pos (M : ℕ) : 0 < sr2hplKc M := by
  unfold sr2hplKc sr2hbMenuG; positivity

theorem sr2hpl_t_pos (M n : ℕ) : 0 < sr2hplT M n := lt_of_lt_of_le one_pos (le_max_left _ _)

/-- `nB < 2·Kc·t`. -/
theorem sr2hpl_nB_lt (M n : ℕ) : sr2hplNB M n < 2 * sr2hplKc M * sr2hplT M n := by
  have hK := sr2hpl_Kc_pos M
  have hd := Nat.div_add_mod (sr2hplNB M n) (sr2hplKc M)
  have hm := Nat.mod_lt (sr2hplNB M n) hK
  unfold sr2hplT
  rcases le_total (sr2hplNB M n / sr2hplKc M) 1 with h | h
  · rw [max_eq_left h]
    have : sr2hplKc M * (sr2hplNB M n / sr2hplKc M) ≤ sr2hplKc M * 1 := Nat.mul_le_mul_left _ h
    omega
  · rw [max_eq_right h]
    generalize sr2hplNB M n / sr2hplKc M = q at h hd
    generalize sr2hplNB M n % sr2hplKc M = r at hd hm
    nlinarith

/-- `2·10⁹·G·(t − 1) + 1 ≤ nB` whenever `G ≤ sr2hbMenuG M`. -/
theorem sr2hpl_slack {M : ℕ} (hM : 0 < M) (n G : ℕ) (hG : G ≤ sr2hbMenuG M) :
    2 * 10 ^ 92 * G * (sr2hplT M n - 1) + 1 ≤ sr2hplNB M n := by
  have hpos := sr2hpl_nB_pos hM n
  have hK := sr2hpl_Kc_pos M
  unfold sr2hplT
  rcases le_total (sr2hplNB M n / sr2hplKc M) 1 with h | h
  · rw [max_eq_left h]; simpa using hpos
  · rw [max_eq_right h]
    have h1 : 2 * 10 ^ 92 * G ≤ sr2hplKc M := Nat.mul_le_mul_left _ hG
    have h2 := Nat.div_mul_le_self (sr2hplNB M n) (sr2hplKc M)
    have h3 : 2 * 10 ^ 92 * G * (sr2hplNB M n / sr2hplKc M - 1) ≤
        sr2hplKc M * (sr2hplNB M n / sr2hplKc M - 1) := Nat.mul_le_mul_right _ h1
    generalize sr2hplNB M n / sr2hplKc M = q at h h2 h3
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have e : q + 1 - 1 = q := by omega
    rw [e] at h3 ⊢
    have : sr2hplKc M * q + sr2hplKc M ≤ sr2hplNB M n := by
      have := h2; rw [Nat.add_mul, one_mul, Nat.mul_comm] at this; exact this
    omega

/-! ## 2. The seed count -/

theorem sr2hpl_sq_le : ∀ M : ℕ, 10 ≤ M → M * M + 9 * M ≤ 2 ^ M := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem sr2hpl_seedW_le {τ : Sr2lakTy} {M : ℕ} (hM : 10 ≤ M) (hO : τ.nO ≤ M) :
    sr2lagSeedW τ ≤ 2 ^ 2 ^ M := by
  unfold sr2lagSeedW
  have h1 : Nat.factorial τ.nO ≤ 2 ^ (M * M) := by
    calc Nat.factorial τ.nO ≤ τ.nO ^ τ.nO := Nat.factorial_le_pow τ.nO
      _ ≤ (2 ^ M) ^ M := (Nat.pow_le_pow_left (hO.trans Nat.lt_two_pow_self.le) τ.nO).trans
          (Nat.pow_le_pow_right (by positivity) hO)
      _ = 2 ^ (M * M) := by rw [← pow_mul]
  have h2 : 272 ^ τ.nO ≤ 2 ^ (9 * M) := by
    calc 272 ^ τ.nO ≤ 512 ^ M := (Nat.pow_le_pow_left (by norm_num) _).trans
          (Nat.pow_le_pow_right (by norm_num) hO)
      _ = 2 ^ (9 * M) := by rw [pow_mul]; norm_num
  calc Nat.factorial τ.nO * 272 ^ τ.nO ≤ 2 ^ (M * M) * 2 ^ (9 * M) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (M * M + 9 * M) := by rw [pow_add]
    _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (sr2hpl_sq_le M hM)

/-- **The seed count fits the menu.** -/
theorem sr2hpl_nseed_le {τ : Sr2lakTy} {M : ℕ} (hM : 10 ≤ M) (hO : τ.nO ≤ M)
    (hAT : τ.ap + τ.tp ≤ M) : sr2lagNSeed τ ≤ sr2hbMenuG M := by
  unfold sr2lagNSeed sr2hbMenuG
  calc sr2lagSeedW τ ^ 2 ^ (τ.ap + τ.tp) ≤ (2 ^ 2 ^ M) ^ 2 ^ M :=
        (Nat.pow_le_pow_left (sr2hpl_seedW_le hM hO) _).trans
          (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by norm_num) hAT))
    _ = 2 ^ 2 ^ (2 * M) := by rw [← pow_mul, ← pow_add, two_mul]

/-! ## 3. Refined groups of a one-type layout -/

theorem sr2hpl_list_sum_range (G : ℕ) (f : ℕ → ℕ) :
    ((List.range G).map f).sum = ∑ g ∈ range G, f g := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem sr2hpl_list_filter_len (m : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((List.range m).filter fun β => decide (p β)).length = ((range m).filter p).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases h : p m
    · rw [if_pos h, Finset.card_insert_of_notMem (fun hm => by simp at hm)]
      simp [h]
    · rw [if_neg h]; simp [h]

section Grp

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2hpl_grp_nodup : (sr2lagGrp φ).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (List.nodup_dedup _)

/-- **Group sizes sum to `nB`.** -/
theorem sr2hpl_sum_blks :
    ∑ g ∈ range (sr2lagGrp φ).length, (sr2lagGBlks φ g).length = lay.nB := by
  have hnd := sr2hpl_grp_nodup φ
  have hf : ∀ β ∈ range lay.nB, (sr2lagGrp φ).idxOf (sr2lagRef φ β) ∈
      range (sr2lagGrp φ).length := fun β hβ =>
    mem_range.2 (List.idxOf_lt_length_iff.2 ((sr2lag_mem_grp φ).2 ⟨β, mem_range.1 hβ, rfl⟩))
  rw [← card_range lay.nB, card_eq_sum_card_fiberwise hf]
  refine sum_congr rfl fun g hg => ?_
  rw [mem_range] at hg
  unfold sr2lagGBlks
  rw [sr2hpl_list_filter_len]
  congr 1
  refine filter_congr fun β hβ => ?_
  have hmem : sr2lagRef φ β ∈ sr2lagGrp φ := (sr2lag_mem_grp φ).2 ⟨β, mem_range.1 hβ, rfl⟩
  have hgt : sr2lagGTy φ g = (sr2lagGrp φ)[g] := by
    simp only [sr2lagGTy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg,
      Option.getD_some]
  rw [hgt]
  constructor
  · intro h; rw [h, hnd.idxOf_getElem]
  · intro h; subst h; rw [List.getElem_idxOf]

theorem sr2hpl_gblks_pos {g : ℕ} (hg : g < (sr2lagGrp φ).length) :
    0 < (sr2lagGBlks φ g).length := by
  obtain ⟨β, hβ, hr⟩ := sr2lag_gty_ref φ hg
  apply List.length_pos_of_mem (a := β)
  simp [sr2lagGBlks, hβ, hr]

/-- **At most `#seeds` groups** in a one-type layout. -/
theorem sr2hpl_grp_le {τ : Sr2lakTy} (hty : ∀ β, lay.ty β = τ) (h0 : ∀ β, lay.blkTy β = 0) :
    (sr2lagGrp φ).length ≤ sr2lagNSeed τ := by
  have hnd := sr2hpl_grp_nodup φ
  have hfst : ∀ r ∈ sr2lagGrp φ, r.1 = 0 ∧ r.2 < sr2lagNSeed τ := by
    intro r hr
    obtain ⟨β, -, rfl⟩ := (sr2lag_mem_grp φ).1 hr
    exact ⟨h0 β, hty β ▸ sr2lag_seed_lt φ β⟩
  have hnd2 : ((sr2lagGrp φ).map Prod.snd).Nodup := by
    refine hnd.map_on fun x hx y hy hxy => Prod.ext ?_ hxy
    rw [(hfst x hx).1, (hfst y hy).1]
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hnd2]
  calc ((sr2lagGrp φ).map Prod.snd).toFinset.card ≤ (range (sr2lagNSeed τ)).card := by
        apply card_le_card
        intro c hc
        simp only [List.mem_toFinset, List.mem_map] at hc
        obtain ⟨r, hr, rfl⟩ := hc
        exact mem_range.2 (hfst r hr).2
    _ = sr2lagNSeed τ := card_range _

end Grp

/-! ## 4. The root entry -/

theorem sr2hpl_copies_bounds {t len : ℕ} (ht : 0 < t) :
    len ≤ t * sr2itCopies t len ∧ t * sr2itCopies t len ≤ len + (t - 1) := by
  unfold sr2itCopies
  have h1 := Nat.div_add_mod (len + t - 1) t
  have h2 := Nat.mod_lt (len + t - 1) ht
  constructor <;> omega

section Ent

variable {τ : Sr2lakTy} {M n dXb dZb : ℕ}

theorem sr2hpl_gblks_le (φ : Sr2lakDig (sr2hplLay τ M n dXb dZb)) (g : ℕ) :
    (sr2lagGBlks φ g).length ≤ sr2hplNB M n := by
  unfold sr2lagGBlks
  exact (List.length_filter_le _ _).trans (by simp [sr2hplLay])

/-- The grouping-slack arithmetic of the root entry (F1): from `M·T + M·G(t−1)`-type bounds
`2·10⁹·X + M ≤ (2·10⁹+1)·(M·nB)`, the window `bw·nB ≤ L + bw` and `(2·10⁹+1)·M ≤ (2·10⁹+2)·bw`,
`10⁹·X ≤ (10⁹+1)(L+1) + 10⁹·M`. -/
theorem sr2hpl_ent_arith {M bw nB L X : ℕ} (hbw : 0 < bw)
    (h1 : 2 * 10 ^ 92 * X + M ≤ (2 * 10 ^ 92 + 1) * (M * nB))
    (h2 : bw * nB ≤ L + bw) (h3 : (2 * 10 ^ 92 + 1) * M ≤ (2 * 10 ^ 92 + 2) * bw) :
    10 ^ 92 * X ≤ (10 ^ 92 + 1) * (L + 1) + 10 ^ 92 * M := by
  have h4 : bw * (2 * 10 ^ 92 * X + M) ≤ (2 * 10 ^ 92 + 1) * M * (L + bw) := by
    calc bw * (2 * 10 ^ 92 * X + M) ≤ bw * ((2 * 10 ^ 92 + 1) * (M * nB)) := Nat.mul_le_mul_left _ h1
      _ = (2 * 10 ^ 92 + 1) * M * (bw * nB) := by ring
      _ ≤ (2 * 10 ^ 92 + 1) * M * (L + bw) := Nat.mul_le_mul_left _ h2
  have h5 : (2 * 10 ^ 92 + 1) * M * L ≤ (2 * 10 ^ 92 + 2) * bw * L := Nat.mul_le_mul_right _ h3
  have h6 : bw * (2 * 10 ^ 92 * X) ≤ bw * ((2 * 10 ^ 92 + 2) * L + 2 * 10 ^ 92 * M) := by
    have e1 : bw * (2 * 10 ^ 92 * X + M) = bw * (2 * 10 ^ 92 * X) + bw * M := by ring
    have e2 : (2 * 10 ^ 92 + 1) * M * (L + bw) = (2 * 10 ^ 92 + 1) * M * L + 2 * 10 ^ 92 * M * bw +
      M * bw := by ring
    have e3 : bw * ((2 * 10 ^ 92 + 2) * L + 2 * 10 ^ 92 * M) = (2 * 10 ^ 92 + 2) * bw * L +
      2 * 10 ^ 92 * M * bw := by ring
    rw [e1, e2] at h4; rw [e3]
    have : bw * M = M * bw := Nat.mul_comm _ _
    omega
  have h7 := Nat.le_of_mul_le_mul_left h6 hbw
  omega

/-- **The root entry** (the `Sel.OK.ent` clause, F1 form): at every digit vector the frame's
entry is the root menu entry of the group copy counts, with the grouping slack, and the total
copy count `T = t·Σks` covers the blocks (`nB ≤ T`, so `log₂ n + 1 ≤ bw·T`). -/
theorem sr2hpl_ent' {a : IncAxes} (hM : 10 ≤ M) (hfac : τ.fac = .sparse a 1)
    (hmenu : sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M)) (hO : τ.nO ≤ M)
    (hAT : τ.ap + τ.tp ≤ M) (φ : Sr2lakDig (sr2hplLay τ M n dXb dZb)) :
    ∃ ks : List ℕ, sr2lagEnt (sr2hplLay τ M n dXb dZb) M φ = sr2hbRootEnt M ks ∧
      ks.length ≤ sr2hbMenuG M ∧ (∀ k ∈ ks, 1 ≤ k ∧ k ≤ sr2hbMenuK M) ∧
      Nat.log2 n + 1 ≤ M * ((sr2hplLay τ M n dXb dZb).t * ks.sum) ∧
      10 ^ 92 * (M * ((sr2hplLay τ M n dXb dZb).t * ks.sum)) ≤
        (10 ^ 92 + 1) * (Nat.log2 n + 1) + 10 ^ 92 * M ∧
      sr2hplNB M n ≤ (sr2hplLay τ M n dXb dZb).t * ks.sum ∧
      Nat.log2 n + 1 ≤ sr2hplBw M * ((sr2hplLay τ M n dXb dZb).t * ks.sum) := by
  have hM0 : 0 < M := by omega
  set G := (sr2lagGrp φ).length with hGdef
  have hG : G ≤ sr2hbMenuG M :=
    (sr2hpl_grp_le φ (τ := τ) (fun _ => rfl) (fun _ => rfl)).trans (sr2hpl_nseed_le hM hO hAT)
  have ht : (sr2hplLay τ M n dXb dZb).t = sr2hplT M n := rfl
  have htp := sr2hpl_t_pos M n
  have hsum := sr2hpl_sum_blks φ
  have hnB : (sr2hplLay τ M n dXb dZb).nB = sr2hplNB M n := rfl
  rw [hnB] at hsum
  have hlow : sr2hplNB M n ≤ ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g := by
    rw [← hsum]
    exact sum_le_sum fun g _ => (sr2hpl_copies_bounds htp).1
  have hT : (sr2hplLay τ M n dXb dZb).t * ((List.range G).map (sr2lagKK φ)).sum =
      ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g := by
    rw [sr2hpl_list_sum_range, ht, Finset.mul_sum]
  have hbwT : Nat.log2 n + 1 ≤ sr2hplBw M * (∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g) :=
    (sr2hpl_nB hM0 n).1.trans (Nat.mul_le_mul_left _ hlow)
  refine ⟨(List.range G).map (sr2lagKK φ), ?_, by simpa using hG, ?_, ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ rfl
    rw [sr2hr_rootEnt_eq hmenu]
    simp only [sr2lagEnt, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    show sr2itScale _ τ.fac = _
    rw [hfac]; simp [sr2itScale]
  · intro k hk
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hk
    rw [List.mem_range] at hg
    have hpos := sr2hpl_gblks_pos φ hg
    have hb := sr2hpl_copies_bounds (len := (sr2lagGBlks φ g).length) htp
    have hle := sr2hpl_gblks_le φ g
    have hlt := sr2hpl_nB_lt M n
    have hK : 2 * sr2hplKc M ≤ sr2hbMenuK M := by
      unfold sr2hplKc sr2hbMenuK; omega
    unfold sr2lagKK
    rw [ht]
    constructor
    · rcases Nat.eq_zero_or_pos (sr2itCopies (sr2hplT M n) (sr2lagGBlks φ g).length) with h | h
      · rw [h] at hb; omega
      · exact h
    · refine le_trans ?_ hK
      by_contra hc
      rw [not_le] at hc
      have : sr2hplT M n * (2 * sr2hplKc M + 1) ≤
          sr2hplT M n * sr2itCopies (sr2hplT M n) (sr2lagGBlks φ g).length :=
        Nat.mul_le_mul_left _ hc
      rw [Nat.mul_add, mul_one, Nat.mul_comm (sr2hplT M n)] at this
      omega
  · rw [hT]
    exact hbwT.trans (Nat.mul_le_mul_right _ (sr2hpl_bw_le M))
  · rw [hT]
    have hup : ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g ≤
        sr2hplNB M n + G * (sr2hplT M n - 1) := by
      calc ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g ≤
            ∑ g ∈ range G, ((sr2lagGBlks φ g).length + (sr2hplT M n - 1)) :=
            sum_le_sum fun g _ => (sr2hpl_copies_bounds htp).2
        _ = sr2hplNB M n + G * (sr2hplT M n - 1) := by
            rw [sum_add_distrib, hsum, sum_const, card_range, smul_eq_mul]
    have hsl := sr2hpl_slack hM0 n G hG
    have h1 : 2 * 10 ^ 92 * (M * ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g) + M ≤
        (2 * 10 ^ 92 + 1) * (M * sr2hplNB M n) := by
      have hA : M * ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g ≤
          M * sr2hplNB M n + M * (G * (sr2hplT M n - 1)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left M hup
      have hB : M * (2 * 10 ^ 92 * G * (sr2hplT M n - 1) + 1) ≤ M * sr2hplNB M n :=
        Nat.mul_le_mul_left M hsl
      have e : M * (2 * 10 ^ 92 * G * (sr2hplT M n - 1) + 1) =
          2 * 10 ^ 92 * (M * (G * (sr2hplT M n - 1))) + M := by ring
      rw [e] at hB
      generalize M * ∑ g ∈ range G, sr2hplT M n * sr2lagKK φ g = A at hA ⊢
      generalize M * sr2hplNB M n = B at hA hB ⊢
      generalize M * (G * (sr2hplT M n - 1)) = C at hA hB
      omega
    have h3 : (2 * 10 ^ 92 + 1) * M ≤ (2 * 10 ^ 92 + 2) * sr2hplBw M := by
      have := sr2hpl_bw_ge_fine M
      omega
    exact sr2hpl_ent_arith (sr2hpl_bw_pos hM0) h1 (sr2hpl_nB hM0 n).2 h3
  · rw [hT]; exact hlow
  · rw [hT]; exact hbwT

/-- **The root entry** (the `Sel.OK.ent` clause): at every digit vector the frame's entry is the
root menu entry of the group copy counts, with the grouping slack. -/
theorem sr2hpl_ent {a : IncAxes} (hM : 10 ≤ M) (hfac : τ.fac = .sparse a 1)
    (hmenu : sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M)) (hO : τ.nO ≤ M)
    (hAT : τ.ap + τ.tp ≤ M) (φ : Sr2lakDig (sr2hplLay τ M n dXb dZb)) :
    ∃ ks : List ℕ, sr2lagEnt (sr2hplLay τ M n dXb dZb) M φ = sr2hbRootEnt M ks ∧
      ks.length ≤ sr2hbMenuG M ∧ (∀ k ∈ ks, 1 ≤ k ∧ k ≤ sr2hbMenuK M) ∧
      Nat.log2 n + 1 ≤ M * ((sr2hplLay τ M n dXb dZb).t * ks.sum) ∧
      10 ^ 92 * (M * ((sr2hplLay τ M n dXb dZb).t * ks.sum)) ≤
        (10 ^ 92 + 1) * (Nat.log2 n + 1) + 10 ^ 92 * M := by
  obtain ⟨ks, h1, h2, h3, h4, h5, -, -⟩ := sr2hpl_ent' hM hfac hmenu hO hAT φ
  exact ⟨ks, h1, h2, h3, h4, h5⟩

/-- The root entry lies in the finite root menu. -/
theorem sr2hpl_ent_mem {a : IncAxes} (hM : 10 ≤ M) (hfac : τ.fac = .sparse a 1)
    (hmenu : sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M)) (hO : τ.nO ≤ M)
    (hAT : τ.ap + τ.tp ≤ M) (φ : Sr2lakDig (sr2hplLay τ M n dXb dZb)) :
    sr2lagEnt (sr2hplLay τ M n dXb dZb) M φ ∈ sr2hbRootMenu M := by
  obtain ⟨ks, he, hl, hk, -⟩ := sr2hpl_ent hM hfac hmenu hO hAT φ
  rw [he]; exact sr2hb_rootMenu_mem M ks hl hk

end Ent

/-- The primary axes of the root (the single `capPrimary` call). -/
noncomputable def sr2hplA : IncAxes := Classical.choose sr2hr_calls

theorem sr2hpl_menu (M : ℕ) : sr2hbPrimaryMenu M = ([IncFactor.sparse sr2hplA 1], M) :=
  sr2hr_menu_eq (Classical.choose_spec sr2hr_calls).1 M

/-! ## 5. Section totals -/

theorem sr2hpl_tot (τ : Sr2lakTy) (M n dXb dZb : ℕ) (f : Sr2lakTy → ℕ) :
    (sr2hplLay τ M n dXb dZb).tot f = sr2hplNB M n * f τ := by
  unfold Sr2lakLay.tot Sr2lakLay.off Sr2lakLay.ty
  simp [sr2hplLay]

/-- **`J` reads only mixed-word digits** (`JT ≤ dX + SP`, needed by the section means), from the
per-block fact `nJ ≤ dXb + sp` (the recipe's `sp = nJ − dX_β`). -/
theorem sr2hpl_JT_le {τ : Sr2lakTy} {M n dXb dZb : ℕ} (h : τ.nJ ≤ dXb + τ.sp) :
    (sr2hplLay τ M n dXb dZb).JT ≤ (sr2hplLay τ M n dXb dZb).dX + (sr2hplLay τ M n dXb dZb).SP := by
  unfold Sr2lakLay.JT Sr2lakLay.SP
  rw [sr2hpl_tot, sr2hpl_tot]
  show sr2hplNB M n * τ.nJ ≤ sr2hplNB M n * dXb + sr2hplNB M n * τ.sp
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h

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
# Planner hub: the root geometry of a core frame (`ModSr2HubPlanFrame`)

The root primary product is one core frame `F : Sr2lcFrame n n nSub` on the root instance with
pool map `sub` (points are `(block, sub-pool)`), as produced by a node-free frame family
(`Sr2lcFrameOK`). Its bins split as `bin P = outer · ACU^t + inner`; the hub runs one product
per outer bin. `Sr2hpxFr` bundles the frame with a name decoder on (outer bin, middle), the
phases and the coefficient bound; `sr2hpxGeo` is the plan geometry with these bins, the key
transporter of `ModSr2HubPlanKey` per outer bin, and given pieces.

* `sr2hpx_frameOK`: every outer bin satisfies the frame clause `Sr2hpGeo.FrameOK` when `F` is
  sound, its block table is **globally** functional in `cu` (`Sr2lnkLocFun`, which sparse
  frames have: `sr2lnk_locFun_split`, see `sr2lsf_ok`) and the decoder decodes enabled donors.
* `sr2hpx_acc_iff`: within an outer bin, a pair is accepted by some tuple iff the two points
  are distinct with the same frame key `(bin, row)` (an edge of the core frame).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Root frame data**: a core frame on `(block, sub-pool)` points, a name decoder on
(outer bin, middle), phases per phase class, the product's coefficient bound, and the two
facts needed to define the outer/inner split. -/
structure Sr2hpxFr (E : Sr2PlanEnv) (nSub : ℕ) where
  F : Sr2lcFrame E.x.n E.x.n nSub
  dec : ℕ → Fin F.nMid → Fin E.x.n
  ξ : ℕ → ZMod (2 ^ E.w)
  Bd : ℕ
  hA : 0 < F.dims.ACU ^ F.t
  hbin : F.nBin ≤ F.nOut * F.dims.ACU ^ F.t

namespace Sr2hpxFr

variable {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)

/-- Number of inner bins of one outer bin. -/
abbrev nIn : ℕ := Fr.F.dims.ACU ^ Fr.F.t

/-- Outer bin of a point. -/
def outer (P : Fin E.x.n × Fin nSub) : Fin Fr.F.nOut :=
  ⟨(Fr.F.bin P).val / Fr.nIn, Nat.div_lt_of_lt_mul
    (lt_of_lt_of_le (Fr.F.bin P).isLt (Fr.hbin.trans_eq (Nat.mul_comm _ _)))⟩

/-- Inner bin of a point. -/
def inner (P : Fin E.x.n × Fin nSub) : Fin Fr.nIn :=
  ⟨(Fr.F.bin P).val % Fr.nIn, Nat.mod_lt _ Fr.hA⟩

/-- Product data of outer bin `b`. -/
def binG (b : Fin Fr.F.nOut) : Sr2hpBinG E nSub where
  nBin := Fr.nIn
  nRow := Fr.F.nRow
  nMid := Fr.F.nMid
  Bd := Fr.Bd
  s := Fr.F.ent
  t := Fr.F.t
  Φ_block := Fr.F.Φ
  pointBin := Fr.inner
  pointFullRow := Fr.F.row
  pointPhase P := Fr.ξ (Fr.F.cls P).val
  leftMiddle := Fr.F.mid
  decodeMid m := some (Fr.dec b.val m)

/-- The key of a point: (inner bin, row). -/
def key (P : Fin E.x.n × Fin nSub) : ℕ × ℕ := ((Fr.inner P).val, (Fr.F.row P).val)

theorem bin_eq_iff (P Q : Fin E.x.n × Fin nSub) (h : Fr.outer P = Fr.outer Q) :
    Fr.F.bin P = Fr.F.bin Q ↔ Fr.inner P = Fr.inner Q := by
  constructor
  · intro h'; unfold inner; simp only [h']
  · intro h'
    have h1 : (Fr.F.bin P).val / Fr.nIn = (Fr.F.bin Q).val / Fr.nIn := congrArg Fin.val h
    have h2 : (Fr.F.bin P).val % Fr.nIn = (Fr.F.bin Q).val % Fr.nIn := congrArg Fin.val h'
    apply Fin.ext
    rw [← Nat.div_add_mod (Fr.F.bin P).val Fr.nIn, ← Nat.div_add_mod (Fr.F.bin Q).val Fr.nIn,
      h1, h2]

end Sr2hpxFr

/-- **The root geometry** of a frame, sub-pools and pieces: outer bins of the frame, the key
transporter per outer bin. -/
def sr2hpxGeo {E : Sr2PlanEnv} {nPools nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (nPieces : ℕ)
    (pieces : Fin nPieces → Sr2hpPcG E nSub Fr.F.nOut) : Sr2hpGeo E nPools where
  nSub := nSub
  sub := sub
  orig := orig
  nOuter := Fr.F.nOut
  outerOf := Fr.outer
  bins := Fr.binG
  nPieces := nPieces
  pieces := pieces
  X := PUnit
  K := PUnit
  U := PUnit
  V := PUnit
  Inv := ℕ × ℕ
  Lbl := Fin E.x.n × Fin nSub
  instXg := inferInstance
  instXf := inferInstance
  instXd := inferInstance
  instXo := inferInstance
  instKg := inferInstance
  instKf := inferInstance
  instKd := inferInstance
  instKo := inferInstance
  instUd := inferInstance
  instUo := inferInstance
  instVd := inferInstance
  instVo := inferInstance
  instInvd := inferInstance
  instLbld := inferInstance
  instLblf := inferInstance
  A _ := sr2hpkA
  toPhys _ := sr2hpkPhys Fr.key

section Frame

variable {E : Sr2PlanEnv} {nPools nSub : ℕ} (Fr : Sr2hpxFr E nSub)
  (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (nPieces : ℕ)
  (pieces : Fin nPieces → Sr2hpPcG E nSub Fr.F.nOut)

/-- **Accepted pairs** of an outer bin are the frame's edges: distinct points of that outer bin
with the same `(bin, row)`. -/
theorem sr2hpx_acc_iff (b : Fin Fr.F.nOut) (D R : Fin E.x.n × Fin nSub) (hD : Fr.outer D = b)
    (hR : Fr.outer R = b) :
    (∃ τ : TransporterTuple (sr2hpxGeo Fr sub orig nPieces pieces).Lbl
        (sr2hpxGeo Fr sub orig nPieces pieces).X (sr2hpxGeo Fr sub orig nPieces pieces).K,
      accepts ((sr2hpxGeo Fr sub orig nPieces pieces).A b) τ
        ((sr2hpxGeo Fr sub orig nPieces pieces).toPhys b D)
        ((sr2hpxGeo Fr sub orig nPieces pieces).toPhys b R)) ↔
      Fr.F.bin D = Fr.F.bin R ∧ Fr.F.row D = Fr.F.row R ∧ D ≠ R := by
  have h := sr2hpk_accepts_iff Fr.key D R
  refine h.trans ?_
  rw [Fr.bin_eq_iff D R (hD.trans hR.symm)]
  unfold Sr2hpxFr.key
  constructor
  · rintro ⟨hk, hne⟩
    exact ⟨Fin.ext (congrArg Prod.fst hk), Fin.ext (congrArg Prod.snd hk), hne⟩
  · rintro ⟨h1, h2, hne⟩
    exact ⟨by rw [h1, h2], hne⟩

/-- **The frame clause of every outer bin.** -/
theorem sr2hpx_frameOK {menu : List (List IncFactor × ℕ)}
    (hF : Sr2lcFrameOK menu (rootInstOfListInst E.x E.w) sub Fr.F)
    (hloc : Sr2lnkLocFun Fr.F.dims Fr.F.Φ)
    (hdec : ∀ v j, ((rootInstOfListInst E.x E.w).L v j).Nonempty →
      Fr.dec ((Fr.F.bin (v, sub j)).val / Fr.nIn) (Fr.F.mid v j) = j)
    (b : Fin Fr.F.nOut) : (sr2hpxGeo Fr sub orig nPieces pieces).FrameOK b := by
  have hen : ∀ v j, (((sr2hpxGeo Fr sub orig nPieces pieces).binInst b).L v j).Nonempty →
      Fr.outer (v, sub j) = b ∧ ((rootInstOfListInst E.x E.w).L v j).Nonempty := by
    intro v j h
    unfold Sr2hpGeo.binInst srBinRestrictInst at h
    dsimp only at h
    split_ifs at h with hk
    · exact ⟨hk, h⟩
    · simp at h
  obtain ⟨hpBC, hpAB, hpAC, hpACU, hpABU, hpCU⟩ := hF.pos
  refine ⟨hF.nI, le_rfl, hF.nMid, hF.nRow, hpACU, hpABU, hpCU, ?_, ?_, ?_,
    sr2hpk_inj _, fun p₁ p₂ => ?_⟩
  · intro v j h
    obtain ⟨hb, hL⟩ := hen v j h
    show some (Fr.dec b.val (Fr.F.mid v j)) = some j
    rw [← hb]
    exact congrArg some (hdec v j hL)
  · intro v j h
    obtain ⟨-, hL⟩ := hen v j h
    exact hF.phi_on v j hL
  · intro acu hacu abu habu c₁ hc₁ c₂ hc₂ h₁ h₂
    exact hloc acu abu c₁ c₂ hacu habu hc₁ hc₂ h₁ h₂
  · refine Iff.trans ?_ (sr2hpk_sameKey_iff Fr.key p₁ p₂).symm
    unfold Sr2hpxFr.key
    constructor
    · rintro ⟨h1, h2⟩
      show ((Fr.inner p₁).val, (Fr.F.row p₁).val) = ((Fr.inner p₂).val, (Fr.F.row p₂).val)
      have h1' : Fr.inner p₁ = Fr.inner p₂ := h1
      have h2' : Fr.F.row p₁ = Fr.F.row p₂ := h2
      rw [h1', h2']
    · intro hk
      exact ⟨Fin.ext (congrArg Prod.fst hk), Fin.ext (congrArg Prod.snd hk)⟩

end Frame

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
# Planner hub: index chunks for canonical batching (`ModSr2HubPlanChunk`)

A list `l` is cut into the
chunks `sr2hpcCh l b c = (l.drop (c·b)).take b`, `c < sr2hpcNCh l b = ⌈|l| / b⌉`. For `b > 0`:
* `sr2hpc_mem_ch_iff`: `x ∈ chunk c ↔ ∃ i ∈ [c·b, c·b + b), l[i] = x`;
* `sr2hpc_ch_ne_nil`: chunks below `⌈|l|/b⌉` are nonempty; `sr2hpc_ch_len`: at most `b` long;
* `sr2hpc_mem_ch`: every element is in chunk `idx / b`, which is below `⌈|l|/b⌉`;
* `sr2hpc_ch_uniq`: in a nodup list an element is in only one chunk; `sr2hpc_ch_inj`: distinct
  chunk indices below `⌈|l|/b⌉` give distinct chunks; `sr2hpc_ch_nodup`, `sr2hpc_ch_sub`.
-/

namespace APSPResearch.Modular.SharedRows

variable {α : Type*}

/-- Chunk `c` of size `b`. -/
def sr2hpcCh (l : List α) (b c : ℕ) : List α := (l.drop (c * b)).take b

/-- Number of chunks `⌈|l| / b⌉`. -/
def sr2hpcNCh (l : List α) (b : ℕ) : ℕ := (l.length + b - 1) / b

theorem sr2hpc_mem_ch_iff (l : List α) (b c : ℕ) (x : α) :
    x ∈ sr2hpcCh l b c ↔
      ∃ i, c * b ≤ i ∧ i < c * b + b ∧ ∃ h : i < l.length, l[i] = x := by
  unfold sr2hpcCh
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop, lt_min_iff] at hj
    refine ⟨c * b + j, by omega, by omega, by omega, ?_⟩
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨i, h1, h2, h3, rfl⟩
    refine ⟨i - c * b, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, lt_min_iff]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega

theorem sr2hpc_ch_sub (l : List α) (b c : ℕ) : sr2hpcCh l b c ⊆ l := fun _ hx =>
  List.mem_of_mem_drop (List.mem_of_mem_take hx)

theorem sr2hpc_ch_len (l : List α) (b c : ℕ) : (sr2hpcCh l b c).length ≤ b :=
  List.length_take_le _ _

theorem sr2hpc_ch_nodup {l : List α} (hl : l.Nodup) (b c : ℕ) : (sr2hpcCh l b c).Nodup :=
  hl.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

theorem sr2hpc_ch_ne_nil {l : List α} {b c : ℕ} (hb : 0 < b) (hc : c < sr2hpcNCh l b) :
    sr2hpcCh l b c ≠ [] := by
  unfold sr2hpcNCh at hc
  have h1 : (c + 1) * b ≤ l.length + b - 1 := by
    have := (Nat.le_div_iff_mul_le hb).1 (Nat.succ_le_of_lt hc); simpa using this
  have h2 : c * b < l.length := by rw [Nat.add_mul, one_mul] at h1; omega
  intro h
  have := (sr2hpc_mem_ch_iff l b c l[c * b]).2 ⟨c * b, le_rfl, by omega, h2, rfl⟩
  rw [h] at this; exact List.not_mem_nil this

theorem sr2hpc_mem_ch {l : List α} {b : ℕ} (hb : 0 < b) (i : ℕ) (hi : i < l.length) :
    l[i] ∈ sr2hpcCh l b (i / b) ∧ i / b < sr2hpcNCh l b := by
  refine ⟨(sr2hpc_mem_ch_iff l b _ _).2 ⟨i, Nat.div_mul_le_self i b, ?_, hi, rfl⟩, ?_⟩
  · have := Nat.lt_div_mul_add (a := i) hb; linarith [Nat.mul_comm (i / b) b]
  · unfold sr2hpcNCh
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hb]
    have := Nat.div_mul_le_self i b
    have h : i / b * b + b ≤ l.length + b - 1 := by omega
    simpa [Nat.add_mul] using h

theorem sr2hpc_ch_uniq {l : List α} (hl : l.Nodup) {b c₁ c₂ : ℕ} (_hb : 0 < b) {x : α}
    (h₁ : x ∈ sr2hpcCh l b c₁) (h₂ : x ∈ sr2hpcCh l b c₂) : c₁ = c₂ := by
  obtain ⟨i₁, a₁, b₁, hi₁, e₁⟩ := (sr2hpc_mem_ch_iff l b c₁ x).1 h₁
  obtain ⟨i₂, a₂, b₂, hi₂, e₂⟩ := (sr2hpc_mem_ch_iff l b c₂ x).1 h₂
  have hi : i₁ = i₂ := (hl.getElem_inj_iff).1 (e₁.trans e₂.symm)
  subst hi
  have k₁ : i₁ / b = c₁ := Nat.div_eq_of_lt_le a₁ (by simpa [Nat.add_mul] using b₁)
  have k₂ : i₁ / b = c₂ := Nat.div_eq_of_lt_le a₂ (by simpa [Nat.add_mul] using b₂)
  rw [← k₁, ← k₂]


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
# Planner hub: the canonical selection (`ModSr2HubPlanCanon`)

Everything the root plan selects besides the frame
digits is a **function** of the frame `Fr`, the sub-pools `sub` and the labelling `lab`:

* **child parameters** `sr2hpcPar E sig` (a rule of the tuple's crossing counts): `e = Σ sig`,
  `N = 2^⌊log₂ n·199401/200000⌋`, `x = e / log₂ N`, tail iff `x > 79/250`, `f` the first family
  with `x ≤ stop f` (`sr2hpcFam`), `s = 1`, `wRed = min w (⌊log₂ N·w_f(x)⌋ + 3)` for non-tails (so
  `2^{wRed+s} ≤ 16 N^{w_f(x)}`) and `wRed = w` (full order) for tails; chunk sizes `bR = N^{1−x}`, `bC = N^{1−ν−x}` (`1` for tails),
  as exact powers of two (`srExpSizeExact`);
* **rectangles**, one per tuple `τ`: rows `sr2hpcRows τ` = the frame-edge pairs `(R, D)` with an
  enabled donor name `j` labelled `τ`; columns `sr2hpcCols τ` = the enabled names of its rows;
  slab `sr2hpcSlab τ` = the reads `i` at its cells;
* **pieces**: keys `(τ, b, cr, c)` (`sr2hpcKeys`, product order) with row chunk `cr` of **all**
  rows of `τ` (fix A: a tuple's rows scatter over the fixed-word orbits, so per-bin chunks would
  make `n^{Ω(1)}` pieces per tuple), `b` the **tag** bin of the chunk (outer bin of its first
  row, `sr2hpcTag`; the rows of a piece may lie in other bins, see `ModSr2HubPlanGeom4`), column chunk `c / 2` (`sr2hpcCh`, ModSr2HubPlanChunk) and **slab half**
  `c % 2`: the piece's slab is `sr2hpcSlabH τ (c % 2)`, the reads `i` of the tuple's slab with
  `i % 2 = c % 2`. So a piece's slab has at most `⌈n/2⌉ ≤ 2^{⌊log₂ n⌋}` reads
  (`sr2hpc_piece_slab_len`), which keeps the child's `numJ`/`capB` within `4·N^{1+J}` at every
  `n` (the whole slab can be all `n` reads, and `4·N^{1+J}` is only `2^{⌊log₂ n⌋}` when
  `599·⌊log₂ n⌋ mod 200000 ∈ [1, 598]`).

The lemmas give the old `Sel.OK` rectangle/batching clauses (`ModSr2HubPlanSel`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Child parameters -/

/-- Child parameters of a rectangle (shared by its pieces). -/
structure Sr2hpyPar (E : Sr2PlanEnv) where
  tail : Bool
  N : ℕ
  f : Fin 6
  e : ℕ
  wRed : ℕ
  s : ℕ

/-- Root child base `N = 2^⌊log₂ n·199401/200000⌋`. -/
def sr2hpcN (n : ℕ) : ℕ := 2 ^ ((Nat.log2 n * 199401) / 200000)

/-- The family of exchange rate `x`: the first `g` with `x ≤ stop g`. -/
def sr2hpcFam (x : ℚ) : Fin 6 :=
  ((List.finRange 6).find? fun g => decide (x ≤ srFamStop2 g)).getD 0

/-- **The child-parameter rule** of a tuple with crossing counts `sig`. -/
def sr2hpcPar (E : Sr2PlanEnv) (sig : List ℕ) : Sr2hpyPar E where
  tail := decide (srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum)
  N := sr2hpcN E.x.n
  f := sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum)
  e := sig.sum
  wRed := if srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum then E.w
    else min E.w (srDyadicExpExact (Nat.log2 (sr2hpcN E.x.n))
      (srFamOrder2 (sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum))
        (srExchRate (sr2hpcN E.x.n) sig.sum)) + 3)
  s := 1

/-- Row chunk size `N^{1−x}`. -/
def sr2hpcBR {E : Sr2PlanEnv} (P : Sr2hpyPar E) : ℕ := srExpSizeExact P.N (1 - srExchRate P.N P.e)

/-- Column chunk size `N^{1−ν−x}` (`1` for tail rectangles). -/
def sr2hpcBC {E : Sr2PlanEnv} (P : Sr2hpyPar E) : ℕ :=
  if P.tail then 1 else srExpSizeExact P.N (1 - srNu2 - srExchRate P.N P.e)

theorem sr2hpc_BR_pos {E : Sr2PlanEnv} (P : Sr2hpyPar E) : 0 < sr2hpcBR P := by
  unfold sr2hpcBR srExpSizeExact; positivity

theorem sr2hpc_BC_pos {E : Sr2PlanEnv} (P : Sr2hpyPar E) : 0 < sr2hpcBC P := by
  unfold sr2hpcBC srExpSizeExact; split_ifs <;> positivity

theorem sr2hpc_fam_eq {x : ℚ} {f : Fin 6} (h1 : x ≤ srFamStop2 f)
    (h2 : ∀ g : Fin 6, g < f → srFamStop2 g < x) : sr2hpcFam x = f := by
  have hl : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  unfold sr2hpcFam
  rw [hl]
  have hd : ∀ g : Fin 6, g < f → decide (x ≤ srFamStop2 g) = false :=
    fun g hg => decide_eq_false (not_le.2 (h2 g hg))
  fin_cases f <;> simp only [List.find?]
  · rw [decide_eq_true (show x ≤ srFamStop2 0 from h1)]; rfl
  · rw [hd 0 (by decide), decide_eq_true (show x ≤ srFamStop2 1 from h1)]; rfl
  · rw [hd 0 (by decide), hd 1 (by decide), decide_eq_true (show x ≤ srFamStop2 2 from h1)]; rfl
  · rw [hd 0 (by decide), hd 1 (by decide), hd 2 (by decide),
      decide_eq_true (show x ≤ srFamStop2 3 from h1)]; rfl
  · rw [hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
      decide_eq_true (show x ≤ srFamStop2 4 from h1)]; rfl
  · rw [hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide),
      hd 4 (by decide), decide_eq_true (show x ≤ srFamStop2 5 from h1)]; rfl

theorem sr2hpc_par_N (E : Sr2PlanEnv) (sig : List ℕ) :
    (sr2hpcPar E sig).N = 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) := rfl

theorem sr2hpc_par_tail (E : Sr2PlanEnv) (sig : List ℕ) :
    (sr2hpcPar E sig).tail = true ↔
      srTail2 < srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e := by
  simp [sr2hpcPar]

theorem sr2hpc_par_W (E : Sr2PlanEnv) (sig : List ℕ) :
    (sr2hpcPar E sig).wRed ≤ E.w ∧ 1 ≤ (sr2hpcPar E sig).s := by
  refine ⟨?_, le_rfl⟩
  show (if _ then _ else _) ≤ _
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Non-tail rectangles use the family order: `wRed = min w (⌊log₂ N·w_f(x)⌋ + 3)`. -/
theorem sr2hpc_par_wRed_nt (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = false) :
    (sr2hpcPar E sig).wRed = min E.w (srDyadicExpExact (Nat.log2 (sr2hpcN E.x.n))
      (srFamOrder2 (sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum))
        (srExchRate (sr2hpcN E.x.n) sig.sum)) + 3) := by
  have h : ¬ srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum := by
    intro h'; simp [sr2hpcPar, h'] at ht
  show (if _ then _ else _) = _
  rw [if_neg h]

theorem sr2hpc_par_wRed_tail (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = true) :
    (sr2hpcPar E sig).wRed = E.w := by
  have h : srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum := by simpa [sr2hpcPar] using ht
  show (if _ then _ else _) = _
  rw [if_pos h]

theorem sr2hpc_par_pow (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = false) :
    2 ^ ((sr2hpcPar E sig).wRed + (sr2hpcPar E sig).s) ≤
      16 * srExpSizeExact (sr2hpcPar E sig).N
        (srFamOrder2 (sr2hpcPar E sig).f
          (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e)) := by
  have key : ∀ w K : ℕ, 2 ^ (min w (K + 3) + 1) ≤ 16 * 2 ^ K := fun w K =>
    calc 2 ^ (min w (K + 3) + 1) ≤ 2 ^ (K + 3 + 1) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (min_le_right _ _) 1)
      _ = 16 * 2 ^ K := by rw [pow_add, pow_add]; ring
  rw [sr2hpc_par_wRed_nt E sig ht]
  exact key _ _

theorem sr2hpc_x_nonneg (N e : ℕ) : 0 ≤ srExchRate N e := by
  unfold srExchRate
  exact div_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left _ _))

/-- **Non-tail rectangles use the first stop `≥ x`.** -/
theorem sr2hpc_par_F (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = false) :
    let x := srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e
    srFamChargedL2 (sr2hpcPar E sig).f ≤ x ∧ x ≤ srFamStop2 (sr2hpcPar E sig).f ∧
      srInFamInterval2 (sr2hpcPar E sig).f x ∧
      ∀ g : Fin 6, g < (sr2hpcPar E sig).f → srFamStop2 g < x := by
  intro x
  have hx : x ≤ srTail2 := by
    have := (sr2hpc_par_tail E sig).not.1 (by simp [ht])
    exact not_lt.1 this
  obtain ⟨f, h1, h2, h3, h4⟩ := sr2sk_famCover_done x (sr2hpc_x_nonneg _ _) hx
  have hf : (sr2hpcPar E sig).f = f := sr2hpc_fam_eq h2 h4
  rw [hf]
  exact ⟨h1, h2, h3, h4⟩

/-! ## 2. Rectangles -/

section Rect

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Points `(block, sub-pool)`, product order. -/
def sr2hpcPts : List (Fin E.x.n × Fin nSub) := List.finRange E.x.n ×ˢ List.finRange nSub

/-- Enabled donor name `j` at donor point `D`. -/
def sr2hpcEn (D : Fin E.x.n × Fin nSub) (j : Fin E.x.n) : Bool :=
  decide (sub j = D.2 ∧ ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty)

/-- **Rows of tuple `τ`**: frame-edge pairs `(R, D)` with an enabled donor labelled `τ`. -/
def sr2hpcRows (τ : ℕ) : List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  (sr2hpcPts E ×ˢ sr2hpcPts E).filter fun x =>
    decide (Fr.F.bin x.1 = Fr.F.bin x.2 ∧ Fr.F.row x.1 = Fr.F.row x.2 ∧ x.1 ≠ x.2 ∧
      ∃ j : Fin E.x.n, sr2hpcEn E sub x.2 j = true ∧ lab.etup (x.2.1, j, x.1.1, x.1.2) = τ)

/-- **Columns of tuple `τ`**: the enabled names of its rows. -/
def sr2hpcCols (τ : ℕ) : List (Fin E.x.n) :=
  (List.finRange E.x.n).filter fun j => (sr2hpcRows E sub Fr lab τ).any fun x => sr2hpcEn E sub x.2 j

/-- **Slab of tuple `τ`**: the reads `i` of the blocks of its rows (mask-free: discovery costs `O(n)` per row). -/
def sr2hpcSlab (τ : ℕ) : List (Fin E.x.n) :=
  (List.finRange E.x.n).filter fun i => (sr2hpcRows E sub Fr lab τ).any fun x =>
    decide (∃ r : Fin E.R, E.readBlk r = x.1.1 ∧ E.readI r = i)

/-- **Slab half** `h` of tuple `τ`: the reads `i` of its slab with `i % 2 = h`. -/
def sr2hpcSlabH (τ h : ℕ) : List (Fin E.x.n) :=
  (sr2hpcSlab E sub Fr lab τ).filter fun i => decide (i.val % 2 = h)


theorem sr2hpc_pts_nodup : (sr2hpcPts E (nSub := nSub)).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

theorem sr2hpc_mem_pts (P : Fin E.x.n × Fin nSub) : P ∈ sr2hpcPts E :=
  List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

theorem sr2hpc_rows_nodup (τ : ℕ) : (sr2hpcRows E sub Fr lab τ).Nodup :=
  ((sr2hpc_pts_nodup E).product (sr2hpc_pts_nodup E)).filter _

theorem sr2hpc_cols_nodup (τ : ℕ) : (sr2hpcCols E sub Fr lab τ).Nodup :=
  (List.nodup_finRange _).filter _

theorem sr2hpc_slab_nodup (τ : ℕ) : (sr2hpcSlab E sub Fr lab τ).Nodup :=
  (List.nodup_finRange _).filter _

theorem sr2hpc_slabH_nodup (τ h : ℕ) : (sr2hpcSlabH E sub Fr lab τ h).Nodup :=
  (sr2hpc_slab_nodup E sub Fr lab τ).filter _

theorem sr2hpc_mem_slabH {τ h : ℕ} {i : Fin E.x.n} :
    i ∈ sr2hpcSlabH E sub Fr lab τ h ↔ i ∈ sr2hpcSlab E sub Fr lab τ ∧ i.val % 2 = h := by
  unfold sr2hpcSlabH
  rw [List.mem_filter, decide_eq_true_iff]

/-- A slab half has at most `⌈n/2⌉` reads. -/
theorem sr2hpc_slabH_len (τ h : ℕ) : (sr2hpcSlabH E sub Fr lab τ h).length ≤ (E.x.n + 1) / 2 := by
  rw [← List.toFinset_card_of_nodup (sr2hpc_slabH_nodup E sub Fr lab τ h)]
  have : (sr2hpcSlabH E sub Fr lab τ h).toFinset.card ≤ (Finset.range ((E.x.n + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin E.x.n => i.val / 2)
    · intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := i.isLt
      omega
    · intro i₁ h₁ i₂ h₂ he
      simp only [Finset.mem_coe, List.mem_toFinset] at h₁ h₂
      have e₁ := ((sr2hpc_mem_slabH E sub Fr lab).1 h₁).2
      have e₂ := ((sr2hpc_mem_slabH E sub Fr lab).1 h₂).2
      simp only at he
      apply Fin.ext
      omega
  simpa using this


theorem sr2hpc_mem_rows {τ : ℕ} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} :
    x ∈ sr2hpcRows E sub Fr lab τ ↔
      Fr.F.bin x.1 = Fr.F.bin x.2 ∧ Fr.F.row x.1 = Fr.F.row x.2 ∧ x.1 ≠ x.2 ∧
        ∃ j : Fin E.x.n, sr2hpcEn E sub x.2 j = true ∧ lab.etup (x.2.1, j, x.1.1, x.1.2) = τ := by
  unfold sr2hpcRows
  rw [List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_product.2 ⟨sr2hpc_mem_pts E _, sr2hpc_mem_pts E _⟩, h⟩⟩



theorem sr2hpc_outer_eq {R D : Fin E.x.n × Fin nSub} (h : Fr.F.bin R = Fr.F.bin D) :
    Fr.outer R = Fr.outer D := by
  apply Fin.ext
  show (Fr.F.bin R).val / Fr.nIn = (Fr.F.bin D).val / Fr.nIn
  rw [h]

/-- Rows are frame edges in one outer bin. -/
theorem sr2hpc_redge {τ : ℕ} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) :
    Fr.outer x.1 = Fr.outer x.2 ∧ Fr.F.bin x.1 = Fr.F.bin x.2 ∧ Fr.F.row x.1 = Fr.F.row x.2 ∧
      x.1 ≠ x.2 := by
  obtain ⟨hb, hr, hne, -⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx
  exact ⟨sr2hpc_outer_eq E Fr hb, hb, hr, hne⟩

theorem sr2hpc_en_iff {D : Fin E.x.n × Fin nSub} {j : Fin E.x.n} :
    sr2hpcEn E sub D j = true ↔ sub j = D.2 ∧ ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty := by
  unfold sr2hpcEn; rw [decide_eq_true_iff]

/-- Every enabled name of a row is a column, labelled with the rectangle's tuple (pair-level
labelling). -/
theorem sr2hpc_rtup (hpair : Sr2lakEtupPair sub lab) {τ : ℕ}
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} (hx : x ∈ sr2hpcRows E sub Fr lab τ)
    (j : Fin E.x.n) (hj : sub j = x.2.2) (hL : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty) :
    j ∈ sr2hpcCols E sub Fr lab τ ∧ lab.etup (x.2.1, j, x.1.1, x.1.2) = τ := by
  have hen : sr2hpcEn E sub x.2 j = true := (sr2hpc_en_iff E sub).2 ⟨hj, hL⟩
  refine ⟨?_, ?_⟩
  · unfold sr2hpcCols
    rw [List.mem_filter]
    exact ⟨List.mem_finRange _, List.any_eq_true.2 ⟨x, hx, hen⟩⟩
  · obtain ⟨-, -, -, j', hj', he⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx
    rw [← he]
    have hj'2 := ((sr2hpc_en_iff E sub).1 hj').1
    exact hpair _ _ rfl (by simp only; rw [hj, hj'2]) rfl

/-- Reads at a row's cells are in the slab. -/
theorem sr2hpc_rslab {τ : ℕ} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) (j : Fin E.x.n) (r : Fin E.R) (hj : sub j = x.2.2)
    (hL : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty)
    (hm : srRootEyMask E.x (E.readI r) j = true) (hb : E.readBlk r = x.1.1) :
    E.readI r ∈ sr2hpcSlab E sub Fr lab τ := by
  unfold sr2hpcSlab
  rw [List.mem_filter]
  refine ⟨List.mem_finRange _, List.any_eq_true.2 ⟨x, hx, decide_eq_true_iff.2
    ⟨r, hb, rfl⟩⟩⟩

/-- Every frame-edge pair with an enabled donor is a row of its tuple (labels in range). -/
theorem sr2hpc_rcov
    (hlab : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F, lab.etup x < lab.nT)
    (R D : Fin E.x.n × Fin nSub) (j : Fin E.x.n) (hj : sub j = D.2)
    (hL : ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty) (hb : Fr.F.bin R = Fr.F.bin D)
    (hr : Fr.F.row R = Fr.F.row D) (hne : R ≠ D) :
    ∃ τ : Fin lab.nT, (R, D) ∈ sr2hpcRows E sub Fr lab τ := by
  have hedge : (D.1, j, R.1, R.2) ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F := by
    unfold sr2lcEdges
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hL, ?_, ?_, ?_⟩
    · rw [hj]; intro h; exact hne (Prod.ext (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm)
    · rw [hj]; exact hb.symm
    · rw [hj]; exact hr.symm
  refine ⟨⟨_, hlab _ hedge⟩, (sr2hpc_mem_rows E sub Fr lab).2
    ⟨hb, hr, hne, j, (sr2hpc_en_iff E sub).2 ⟨hj, hL⟩, rfl⟩⟩

/-! ### Length bounds -/

theorem sr2hpc_rows_len (τ : ℕ) :
    (sr2hpcRows E sub Fr lab τ).length ≤ (E.x.n * nSub) * (E.x.n * nSub) := by
  unfold sr2hpcRows
  refine (List.length_filter_le _ _).trans ?_
  simp [sr2hpcPts, List.length_product]

theorem sr2hpc_cols_len (τ : ℕ) : (sr2hpcCols E sub Fr lab τ).length ≤ E.x.n := by
  unfold sr2hpcCols
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2hpc_nch_lt {α : Type*} (l : List α) {b : ℕ} (hb : 0 < b) :
    sr2hpcNCh l b < l.length + 1 := by
  unfold sr2hpcNCh
  rw [Nat.div_lt_iff_lt_mul hb]
  have : l.length ≤ l.length * b := Nat.le_mul_of_pos_right _ hb
  rw [Nat.add_mul, one_mul]; omega

end Rect

/-! ## 3. Pieces -/

section Pieces

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Parameters of tuple `τ`. -/
abbrev sr2hpcParT (τ : ℕ) : Sr2hpyPar E := sr2hpcPar E (lab.sig τ)

/-- Tag bin of row chunk `cr` of tuple `τ`: the outer bin of its first row. -/
def sr2hpcTag (τ cr : ℕ) : Option (Fin Fr.F.nOut) :=
  (sr2hpcCh (sr2hpcRows E sub Fr lab τ) (sr2hpcBR (sr2hpcParT E lab τ)) cr).head?.map
    fun x => Fr.outer x.1

/-- **Piece keys** `(τ, b, cr, c)`: row chunk `cr` of the rows of `τ` (tag bin `b`), column
chunk `c / 2`, slab half `c % 2`; product order. -/
def sr2hpcKeys : List (Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :=
  (List.finRange lab.nT ×ˢ (List.finRange Fr.F.nOut ×ˢ
      (List.range ((E.x.n * nSub) * (E.x.n * nSub) + 1) ×ˢ List.range (2 * (E.x.n + 1))))).filter
    fun k => decide (k.2.2.1 < sr2hpcNCh (sr2hpcRows E sub Fr lab k.1)
        (sr2hpcBR (sr2hpcParT E lab k.1)) ∧
      k.2.2.2 / 2 < sr2hpcNCh (sr2hpcCols E sub Fr lab k.1) (sr2hpcBC (sr2hpcParT E lab k.1)) ∧
      sr2hpcTag E sub Fr lab k.1 k.2.2.1 = some k.2.1)

theorem sr2hpc_keys_nodup : (sr2hpcKeys E sub Fr lab).Nodup :=
  ((List.nodup_finRange _).product ((List.nodup_finRange _).product
    ((List.nodup_range).product List.nodup_range))).filter _

theorem sr2hpc_mem_keys (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    k ∈ sr2hpcKeys E sub Fr lab ↔
      k.2.2.1 < sr2hpcNCh (sr2hpcRows E sub Fr lab k.1) (sr2hpcBR (sr2hpcParT E lab k.1)) ∧
      k.2.2.2 / 2 < sr2hpcNCh (sr2hpcCols E sub Fr lab k.1) (sr2hpcBC (sr2hpcParT E lab k.1)) ∧
      sr2hpcTag E sub Fr lab k.1 k.2.2.1 = some k.2.1 := by
  obtain ⟨τ, b, cr, cc⟩ := k
  unfold sr2hpcKeys
  rw [List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  simp only at h
  have h1 := sr2hpc_nch_lt (sr2hpcRows E sub Fr lab τ) (sr2hpc_BR_pos (sr2hpcParT E lab τ))
  have h2 := sr2hpc_nch_lt (sr2hpcCols E sub Fr lab τ) (sr2hpc_BC_pos (sr2hpcParT E lab τ))
  have h3 : (sr2hpcRows E sub Fr lab τ).length ≤ (E.x.n * nSub) * (E.x.n * nSub) :=
    sr2hpc_rows_len E sub Fr lab τ
  have h4 := sr2hpc_cols_len E sub Fr lab τ
  simp only [List.mem_product, List.mem_finRange, List.mem_range, true_and]
  exact ⟨by omega, by omega⟩

/-- **The piece of a key.** -/
def sr2hpcPiece (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) : Sr2hpPcG E nSub Fr.F.nOut where
  bin := k.2.1
  rows := sr2hpcCh (sr2hpcRows E sub Fr lab k.1) (sr2hpcBR (sr2hpcParT E lab k.1)) k.2.2.1
  cols := sr2hpcCh (sr2hpcCols E sub Fr lab k.1) (sr2hpcBC (sr2hpcParT E lab k.1)) (k.2.2.2 / 2)
  slab := sr2hpcSlabH E sub Fr lab k.1 (k.2.2.2 % 2)
  hslab := sr2hpc_slabH_nodup E sub Fr lab k.1 (k.2.2.2 % 2)
  tail := (sr2hpcParT E lab k.1).tail
  N := (sr2hpcParT E lab k.1).N
  f := (sr2hpcParT E lab k.1).f
  e := (sr2hpcParT E lab k.1).e
  wRed := (sr2hpcParT E lab k.1).wRed
  s := (sr2hpcParT E lab k.1).s
  hwRed := (sr2hpc_par_W E _).1

variable {E sub Fr lab}

theorem sr2hpc_piece_rows_sub (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hpcPiece E sub Fr lab k).rows ⊆ sr2hpcRows E sub Fr lab k.1 :=
  sr2hpc_ch_sub _ _ _

theorem sr2hpc_piece_rows_nodup (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hpcPiece E sub Fr lab k).rows.Nodup :=
  sr2hpc_ch_nodup (sr2hpc_rows_nodup E sub Fr lab _) _ _

theorem sr2hpc_piece_rows_ne {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hpcKeys E sub Fr lab) : (sr2hpcPiece E sub Fr lab k).rows ≠ [] :=
  sr2hpc_ch_ne_nil (sr2hpc_BR_pos _) ((sr2hpc_mem_keys E sub Fr lab k).1 hk).1

theorem sr2hpc_piece_rows_len (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hpcPiece E sub Fr lab k).rows.length ≤ sr2hpcBR (sr2hpcParT E lab k.1) :=
  sr2hpc_ch_len _ _ _

theorem sr2hpc_piece_cols_sub (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hpcPiece E sub Fr lab k).cols ⊆ sr2hpcCols E sub Fr lab k.1 :=
  sr2hpc_ch_sub _ _ _

theorem sr2hpc_piece_cols_nodup (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hpcPiece E sub Fr lab k).cols.Nodup :=
  sr2hpc_ch_nodup (sr2hpc_cols_nodup E sub Fr lab _) _ _


/-- The tag bin of a key is the outer bin of its piece's first row. -/
theorem sr2hpc_piece_tag {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hpcKeys E sub Fr lab) : sr2hpcTag E sub Fr lab k.1 k.2.2.1 = some k.2.1 :=
  ((sr2hpc_mem_keys E sub Fr lab k).1 hk).2.2




/-- **Batching covers**: every (row, column, slab read) of a rectangle is in one of its pieces. -/
theorem sr2hpc_batEx {τ : Fin lab.nT} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) {j : Fin E.x.n} (hj : j ∈ sr2hpcCols E sub Fr lab τ)
    {i : Fin E.x.n} (hi : i ∈ sr2hpcSlab E sub Fr lab τ) :
    ∃ k ∈ sr2hpcKeys E sub Fr lab, k.1 = τ ∧ x ∈ (sr2hpcPiece E sub Fr lab k).rows ∧
      j ∈ (sr2hpcPiece E sub Fr lab k).cols ∧ i ∈ (sr2hpcPiece E sub Fr lab k).slab := by
  obtain ⟨a, ha, hxi⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨a', ha', hji⟩ := List.mem_iff_getElem.1 hj
  obtain ⟨h1, h2⟩ := sr2hpc_mem_ch (sr2hpc_BR_pos (sr2hpcParT E lab τ)) a ha
  obtain ⟨h3, h4⟩ := sr2hpc_mem_ch (sr2hpc_BC_pos (sr2hpcParT E lab τ)) a' ha'
  rw [hxi] at h1
  rw [hji] at h3
  have e1 : (2 * (a' / sr2hpcBC (sr2hpcParT E lab τ)) + i.val % 2) / 2 =
      a' / sr2hpcBC (sr2hpcParT E lab τ) := by omega
  have e2 : (2 * (a' / sr2hpcBC (sr2hpcParT E lab τ)) + i.val % 2) % 2 = i.val % 2 := by omega
  obtain ⟨b, hb⟩ : ∃ b, sr2hpcTag E sub Fr lab τ (a / sr2hpcBR (sr2hpcParT E lab τ)) = some b := by
    unfold sr2hpcTag
    cases hch : sr2hpcCh (sr2hpcRows E sub Fr lab τ) (sr2hpcBR (sr2hpcParT E lab τ))
        (a / sr2hpcBR (sr2hpcParT E lab τ)) with
    | nil => rw [hch] at h1; exact absurd h1 List.not_mem_nil
    | cons y ys => exact ⟨Fr.outer y.1, rfl⟩
  refine ⟨(τ, b, a / sr2hpcBR (sr2hpcParT E lab τ),
    2 * (a' / sr2hpcBC (sr2hpcParT E lab τ)) + i.val % 2),
    (sr2hpc_mem_keys E sub Fr lab _).2 ⟨h2, by simp only; rw [e1]; exact h4, hb⟩, rfl, h1, ?_, ?_⟩
  · show j ∈ sr2hpcCh _ _ ((2 * (a' / sr2hpcBC (sr2hpcParT E lab τ)) + i.val % 2) / 2)
    rw [e1]; exact h3
  · show i ∈ sr2hpcSlabH E sub Fr lab τ ((2 * (a' / sr2hpcBC (sr2hpcParT E lab τ)) + i.val % 2) % 2)
    rw [e2]; exact (sr2hpc_mem_slabH E sub Fr lab).2 ⟨hi, rfl⟩

/-- **Batching is a partition**: two pieces of one rectangle sharing a row, a column and a slab
read are the same key. -/
theorem sr2hpc_batInj {k₁ k₂ : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk₁ : k₁ ∈ sr2hpcKeys E sub Fr lab) (hk₂ : k₂ ∈ sr2hpcKeys E sub Fr lab) (h1 : k₁.1 = k₂.1)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx₁ : x ∈ (sr2hpcPiece E sub Fr lab k₁).rows) (hx₂ : x ∈ (sr2hpcPiece E sub Fr lab k₂).rows)
    {j : Fin E.x.n} (hj₁ : j ∈ (sr2hpcPiece E sub Fr lab k₁).cols)
    (hj₂ : j ∈ (sr2hpcPiece E sub Fr lab k₂).cols) {i : Fin E.x.n}
    (hi₁ : i ∈ (sr2hpcPiece E sub Fr lab k₁).slab) (hi₂ : i ∈ (sr2hpcPiece E sub Fr lab k₂).slab) :
    k₁ = k₂ := by
  have ht₁ := sr2hpc_piece_tag hk₁
  have ht₂ := sr2hpc_piece_tag hk₂
  have hp₁ := ((sr2hpc_mem_slabH E sub Fr lab).1 hi₁).2
  have hp₂ := ((sr2hpc_mem_slabH E sub Fr lab).1 hi₂).2
  obtain ⟨τ₁, b₁, c₁, d₁⟩ := k₁
  obtain ⟨τ₂, b₂, c₂, d₂⟩ := k₂
  simp only at h1 hp₁ hp₂ ht₁ ht₂
  subst h1
  have hc : c₁ = c₂ := sr2hpc_ch_uniq (sr2hpc_rows_nodup E sub Fr lab _)
    (sr2hpc_BR_pos _) hx₁ hx₂
  subst hc
  have hb : b₁ = b₂ := Option.some_injective _ (ht₁.symm.trans ht₂)
  have hd : d₁ / 2 = d₂ / 2 :=
    sr2hpc_ch_uniq (sr2hpc_cols_nodup E sub Fr lab _) (sr2hpc_BC_pos _) hj₁ hj₂
  have hd' : d₁ = d₂ := by omega
  rw [hb, hd']

end Pieces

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
# Planner hub: `BinGeom` and `PiecesSem` of the plan (`ModSr2HubPlanGeom`)

Items 1–3 of `sr2hb_plan`: for any geometry `G` with `G.Ok p` and any addresses `Ad`, the layout
`sr2hpLayout p G Ad` satisfies `BinGeom` (`sr2hpg_binGeom`) and `PiecesSem` (`rfl`).

* queries: `sr2hpg_mem_qList` (membership = kept by the bin), `sr2hpg_qList_nodup`; hence the
  `∃!` clause and the keep clause;
* R4: `sr2hpg_partition` proves `Sr2hpfPartition` for the pieces of every outer bin from the row
  data (`hrowR/hrowD/hrowAcc`) and the exact cover (`hcovEx/hcovInj`), then `sr2hpr_fgn_eq`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-! ## Queries -/

theorem sr2hpg_mem_qList (b : Fin G.nOuter) (r : Fin E.R) (s : Fin G.nSub) :
    (r, s) ∈ G.qList b ↔ G.outerOf (E.readBlk r, s) = b := by
  unfold qList
  constructor
  · intro h
    obtain ⟨r', -, h'⟩ := List.mem_flatMap.1 h
    obtain ⟨s', hs', he⟩ := List.mem_map.1 h'
    cases he
    exact of_decide_eq_true (List.mem_filter.1 hs').2
  · intro h
    exact List.mem_flatMap.2 ⟨r, List.mem_finRange _, List.mem_map.2 ⟨s,
      List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true h⟩, rfl⟩⟩

theorem sr2hpg_qList_nodup (b : Fin G.nOuter) : (G.qList b).Nodup := by
  unfold qList
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · exact ((List.nodup_finRange _).filter _).map (fun x y h => (Prod.mk.inj h).2)
  · refine (List.nodup_finRange _).imp fun {r₁ r₂} hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨_, -, rfl⟩ := h1
    obtain ⟨_, -, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

theorem sr2hpg_L_ne (b : Fin G.nOuter) (v j : Fin E.x.n) (h : ((G.binInst b).L v j).Nonempty) :
    G.outerOf (v, G.sub j) = b ∧ ((rootInstOfListInst E.x E.w).L v j).Nonempty := by
  unfold binInst srBinRestrictInst at h
  dsimp only at h
  split_ifs at h with hk
  · exact ⟨hk, h⟩
  · simp at h

theorem sr2hpg_get_mem (b : Fin G.nOuter) (q : Fin (G.qList b).length) :
    G.outerOf (E.readBlk ((G.qList b).get q).1, ((G.qList b).get q).2) = b :=
  (G.sr2hpg_mem_qList b _ _).1 (List.get_mem _ _)

end Sr2hpGeo

/-! ## The layout's clauses -/

section Layout

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
  (Ad : Sr2hpAddr E G)

theorem sr2hpg_exists_unique (r : Fin E.R) (s : Fin G.nSub) :
    ∃! bq : (Σ b : Fin (sr2hpLayout p G Ad).nBin, Fin ((sr2hpLayout p G Ad).bins b).nQueries),
      ((sr2hpLayout p G Ad).bins bq.1).qRead bq.2 = r ∧
        ((sr2hpLayout p G Ad).bins bq.1).qPool bq.2 = s := by
  have hmem := (G.sr2hpg_mem_qList (G.outerOf (E.readBlk r, s)) r s).2 rfl
  obtain ⟨q, hq⟩ := List.get_of_mem hmem
  refine ⟨⟨G.outerOf (E.readBlk r, s), q⟩, ⟨show ((G.qList _).get q).1 = r by rw [hq],
    show ((G.qList _).get q).2 = s by rw [hq]⟩, ?_⟩
  rintro ⟨b', q'⟩ ⟨h1, h2⟩
  simp only [sr2hpLayout, Sr2hpGeo.binRec] at h1 h2 q'
  have hpair : (G.qList b').get q' = (r, s) := Prod.ext h1 h2
  have hb : b' = G.outerOf (E.readBlk r, s) := by
    have := G.sr2hpg_get_mem b' q'; rw [hpair] at this; exact this.symm
  subst hb
  have hqq : q' = q := (List.nodup_iff_injective_get.1 (G.sr2hpg_qList_nodup _))
    (hpair.trans hq.symm)
  subst hqq; rfl

theorem sr2hpg_keep (b : Fin (sr2hpLayout p G Ad).nBin)
    (q : Fin ((sr2hpLayout p G Ad).bins b).nQueries) :
    ((sr2hpLayout p G Ad).bins b).outerOf
        (E.readBlk (((sr2hpLayout p G Ad).bins b).qRead q), ((sr2hpLayout p G Ad).bins b).qPool q) =
      ((sr2hpLayout p G Ad).bins b).ob :=
  G.sr2hpg_get_mem b q

theorem sr2hpg_qinj (b : Fin (sr2hpLayout p G Ad).nBin) :
    Function.Injective fun q =>
      (((sr2hpLayout p G Ad).bins b).qRead q, ((sr2hpLayout p G Ad).bins b).qPool q) := by
  intro q₁ q₂ h
  exact (List.nodup_iff_injective_get.1 (G.sr2hpg_qList_nodup b)) h

end Layout

/-! ## R4: the per-bin partition -/

section Part

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
  (Ad : Sr2hpAddr E G)



end Part

/-! ## `BinGeom` -/

section Main

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
  (Ad : Sr2hpAddr E G)




end Main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: geometry hypotheses with per-row bins (`ModSr2HubPlanGeom4`)

Prefix `sr2hpg4`. Fix A of the root plan: a piece's rows may lie in different outer bins; the
piece's own `bin` is only a tag. `Sr2hpGeo.Ok4` replaces `Sr2hpGeo.Ok`:
* `hrowB`: the two points of a row lie in one outer bin (the row's bin `outerOf R`);
* `hrowAcc`: some tuple of the row's bin accepts the row;
* `hphase`: phases are bin-independent (`rfl` for `sr2hpxGeo`, where every bin has
  `pointPhase P = Fr.ξ (Fr.F.cls P)`), so the piece's `delta` (read at its tag bin) is the
  row bin's phase difference;
* `hcovEx`/`hcovInj`: the exact cover, without the piece-bin conditions.
`sr2hpg4_geom : G.Ok4 p → BinGeom ∧ PiecesSem` (via `sr2hprw_fgn_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- **Geometry hypotheses with per-row bins.** -/
structure Ok4 (p : ℕ → Fin nPools) : Prop where
  hsub : ∀ j : Fin E.x.n, p j.val = G.orig (G.sub j)
  hframe : ∀ b, G.FrameOK b
  hrowB : ∀ pc r', G.outerOf (G.pcD pc r') = G.outerOf (G.pcR pc r')
  hrowAcc : ∀ pc r', ∃ τ : TransporterTuple G.Lbl G.X G.K,
    accepts (G.A (G.outerOf (G.pcR pc r'))) τ (G.toPhys (G.outerOf (G.pcR pc r')) (G.pcD pc r'))
      (G.toPhys (G.outerOf (G.pcR pc r')) (G.pcR pc r'))
  hphase : ∀ b b', (G.bins b).pointPhase = (G.bins b').pointPhase
  hcovEx : ∀ (b : Fin G.nOuter) (R D : Fin E.x.n × Fin G.nSub) (j i : Fin E.x.n) (r : Fin E.R),
    G.outerOf R = b → G.outerOf D = b → G.sub j = D.2 →
    (∃ τ : TransporterTuple G.Lbl G.X G.K, accepts (G.A b) τ (G.toPhys b D) (G.toPhys b R)) →
    ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty → srRootEyMask E.x i j = true →
    E.readBlk r = R.1 → E.readI r = i →
    ∃ (pc : Fin G.nPieces) (r' : Fin (G.pieces pc).rows.length)
      (j' : Fin (G.pieces pc).cols.length) (i' : Fin (G.pieces pc).slab.length),
      G.pcR pc r' = R ∧ G.pcD pc r' = D ∧ G.pcJ pc j' = j ∧ G.pcI pc i' = i
  hcovInj : ∀ (c₁ c₂ : G.PcCell) (i₁ : Fin (G.pieces c₁.1).slab.length)
    (i₂ : Fin (G.pieces c₂.1).slab.length) (r : Fin E.R),
    G.pcPred c₁.1 c₁.2.1 c₁.2.2 = true → G.pcPred c₂.1 c₂.2.1 c₂.2.2 = true →
    G.pcR c₁.1 c₁.2.1 = G.pcR c₂.1 c₂.2.1 → G.pcD c₁.1 c₁.2.1 = G.pcD c₂.1 c₂.2.1 →
    G.pcJ c₁.1 c₁.2.2 = G.pcJ c₂.1 c₂.2.2 →
    E.readBlk r = (G.pcR c₁.1 c₁.2.1).1 → G.pcI c₁.1 i₁ = E.readI r → G.pcI c₂.1 i₂ = E.readI r →
    srRootEyMask E.x (E.readI r) (G.pcJ c₁.1 c₁.2.2) = true →
    ((rootInstOfListInst E.x E.w).L (G.pcD c₁.1 c₁.2.1).1 (G.pcJ c₁.1 c₁.2.2)).Nonempty →
    c₁ = c₂

end Sr2hpGeo

section Part

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
  (Ad : Sr2hpAddr E G)



end Part

section Main

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
  (Ad : Sr2hpAddr E G)




end Main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the selection rule of the root plan (`ModSr2HubPlanSel`)

`Sr2hpGeo.Sel rg M G` says that the geometry `G` is the root plan **selected** from the
node-free affine frame family `rg M E nSub sub : Sr2lakFD n n w nSub` (ModSr2LayAffineKindFam;
`rg` is the root geometry map, the root analogue of `Sr2lakGeoMap`, at
`srCert2Primary.aff` once the concrete prime-17 geometry exists):

* **frame**: digits `φ` with `pe φ ≤ peB` (the greedy estimator's guarantee), the frame
  `(dat φ).frame sub` at a root menu entry `sr2hbRootEnt M ks` (refined groups) and power `t`
  with `log₂ n < M·t·Σks ≤ (1 + 10⁻⁹)(log₂ n + 1) + M`, with the hypotheses of `sr2lakf_ok`,
  a decoder, and the coefficient bound `Bd ≤ 2^{2(log₂ n + 1)}`;
* **rectangles, batching, child parameters** are canonical functions of the frame, `sub` and the
  labelling (`ModSr2HubPlanCanon`): one rectangle per tuple (`S.rects k`), pieces per outer bin
  and row/column chunk (`S.keys`, `S.pieces`), parameters `sr2hpcPar E (sig k)`; the old clauses
  are lemmas `Sr2hpySel.OK.rnd` … `OK.rparW`;
* **phases**: not part of `OK` (piece-dependent). The merged route adds the clause
  `Sr2h2sPhase` (ModSr2Hub2SelOK): each merged phase test is at most `3×` its candidate bound.

`sr2hpy_ok`: `Sel`, the label validity `S.LabOK` (math half) and `p j = orig (sub j)` give `G.Ok p`, i.e. the frame clause of every outer
bin (`sr2hpx_frameOK`, `sr2lakf_ok`, `sr2lakf_locFun`) and the exact piece cover
`hcovEx/hcovInj`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Dyadic rounding of a power-of-two rpow ratio: `N^a/N^b ≤ 2^{⌈L(a−b)⌉} ≤ 2·N^a/N^b`, `N = 2^L`. -/
theorem sr2hpy_dyad_bounds (k : ℕ) (a b : ℚ) :
    ((2 ^ k : ℕ) : ℝ) ^ ((a : ℚ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ ((b : ℚ) : ℝ) ≤
        (2 : ℝ) ^ (⌈(Nat.log2 (2 ^ k) : ℚ) * (a - b)⌉) ∧
      (2 : ℝ) ^ (⌈(Nat.log2 (2 ^ k) : ℚ) * (a - b)⌉) ≤
        2 * (((2 ^ k : ℕ) : ℝ) ^ ((a : ℚ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ ((b : ℚ) : ℝ)) := by
  rw [Nat.log2_two_pow]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e : ((2 ^ k : ℕ) : ℝ) ^ ((a : ℚ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ ((b : ℚ) : ℝ) =
      (2 : ℝ) ^ (((k * (a - b) : ℚ)) : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, ← Real.rpow_mul h2.le, ← Real.rpow_sub h2]
    ring_nf
  rw [e, ← Real.rpow_intCast]
  have hc1 : ((k * (a - b) : ℚ) : ℝ) ≤ ((⌈(k : ℚ) * (a - b)⌉ : ℤ) : ℝ) := by
    exact_mod_cast Int.le_ceil _
  have hc2 : ((⌈(k : ℚ) * (a - b)⌉ : ℤ) : ℝ) ≤ ((k * (a - b) : ℚ) : ℝ) + 1 := by
    have := Int.ceil_lt_add_one ((k : ℚ) * (a - b))
    exact_mod_cast this.le
  refine ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1, ?_⟩
  calc (2 : ℝ) ^ ((⌈(k : ℚ) * (a - b)⌉ : ℤ) : ℝ) ≤ (2 : ℝ) ^ (((k * (a - b) : ℚ) : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
    _ = 2 * (2 : ℝ) ^ ((k * (a - b) : ℚ) : ℝ) := by
        rw [Real.rpow_add h2, Real.rpow_one]; ring

/-! ## 1. Geometry-level child counts -/

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools) (pc : Fin G.nPieces)








end Sr2hpGeo

/-! ## 2. Selection data -/

/-- **Root geometry map**: the node-free affine family datum of the root primary product for
block size `M`, environment `E` and sub-pools `sub`. -/
abbrev Sr2hpRootGeo :=
  (M : ℕ) → (E : Sr2PlanEnv) → (nSub : ℕ) → (Fin E.x.n → Fin nSub) → (Fin E.x.n → ℕ) →
    0 < E.x.n → Sr2lakFD E.x.n E.x.n E.w nSub

/-- **Sub-pool rank bound** `S = 2^{⌊p·log₂ n⌋}` (`p = srCert2.p = 799647887/2500000000`, the slot
share of the middle): the rank of a name inside its sub-pool (the middle slot) is `< S`. -/
def sr2hpySL (n : ℕ) : ℕ := 2 ^ (Nat.log2 n * 799647887 / 2500000000)

theorem sr2hpySL_pos (n : ℕ) : 0 < sr2hpySL n := pow_pos (by norm_num) _

/-- A rectangle: pair rows `(receiver, donor)`, name columns, slab. -/
structure Sr2hpyRect (E : Sr2PlanEnv) (nSub : ℕ) where
  rows : List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))
  cols : List (Fin E.x.n)
  slab : List (Fin E.x.n)

/-- **Selection data** of a root plan: the sub-pools, the frame digits and the frame (with its
phases). Rectangles, batching and child parameters are canonical (`ModSr2HubPlanCanon`). -/
structure Sr2hpySel (E : Sr2PlanEnv) (rg : Sr2hpRootGeo) (M : ℕ) where
  nSub : ℕ
  sub : Fin E.x.n → Fin nSub
  /-- Rank of a name inside its sub-pool (the middle slot of the geometry; `rk` is taken by the
  rectangle of a piece). -/
  srk : Fin E.x.n → ℕ
  hn : 0 < E.x.n
  φ : Fin (rg M E nSub sub srk hn).nd → Fin (rg M E nSub sub srk hn).rad
  Fr : Sr2hpxFr E nSub

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- The frame datum at the chosen digits. -/
abbrev dat : Sr2lakDat E.x.n E.x.n S.nSub := (rg M E S.nSub S.sub S.srk S.hn).dat S.φ

/-- One rectangle per tuple of the labelling. -/
abbrev nRect : ℕ := S.dat.lab.nT

/-- The canonical rectangle of tuple `k`. -/
def rects (k : Fin S.nRect) : Sr2hpyRect E S.nSub :=
  ⟨sr2hpcRows E S.sub S.Fr S.dat.lab k, sr2hpcCols E S.sub S.Fr S.dat.lab k,
    sr2hpcSlab E S.sub S.Fr S.dat.lab k⟩

/-- The labelling tuple of each rectangle. -/
def rt (k : Fin S.nRect) : ℕ := k.val

/-- Moment class (`0` main, `1` pure) of each rectangle: its population. -/
def rc (k : Fin S.nRect) : Fin 2 := if S.dat.lab.pop k.val = 0 then 0 else 1

/-- Child parameters of each rectangle (the rule `sr2hpcPar` of its crossing counts). -/
def rpar (k : Fin S.nRect) : Sr2hpyPar E := sr2hpcParT E S.dat.lab k

/-- The piece keys. -/
abbrev keys : List (Fin S.dat.lab.nT × Fin S.Fr.F.nOut × ℕ × ℕ) :=
  sr2hpcKeys E S.sub S.Fr S.dat.lab

abbrev nPieces : ℕ := S.keys.length

/-- Rectangle of each piece. -/
def rk (pc : Fin S.nPieces) : Fin S.nRect := (S.keys.get pc).1

/-- The pieces. -/
def pieces (pc : Fin S.nPieces) : Sr2hpPcG E S.nSub S.Fr.F.nOut :=
  sr2hpcPiece E S.sub S.Fr S.dat.lab (S.keys.get pc)

/-- The geometry with phases `ξ` (the selection's own phases: `S.geo S.Fr.ξ`). -/
def geo {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w)) :
    Sr2hpGeo E nPools :=
  sr2hpxGeo { S.Fr with ξ := ξ } S.sub orig S.nPieces S.pieces





/-- Phases on class indices, extended by `0`. -/
def extξ (ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) : ℕ → ZMod (2 ^ E.w) :=
  fun c => if h : c < S.Fr.F.nCls then ξ ⟨c, h⟩ else 0


/-- **The selection rule** (see the module doc): frame digits with `pe ≤ peB`, the frame's
validity facts (`hloc`, `hpts`, `hpair` as the affine lemmas state them), sub-pool decoding
`hsubdec`, decoder,
coefficient bound and phases. Rectangles/batching/parameters are canonical. -/
structure OK {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) : Prop where
  -- frame
  pe : (rg M E S.nSub S.sub S.srk S.hn).pe (sr2lcDigits S.φ) ≤ (rg M E S.nSub S.sub S.srk S.hn).peB
  /-- The frame's menu entry is a root menu entry (refined groups, `ModSr2HubDefs`): `ks` the
  copy counts of the groups present, with the grouping slack of `BinScale`. -/
  ent : ∃ ks : List ℕ, S.dat.ent = sr2hbRootEnt M ks ∧ ks.length ≤ sr2hbMenuG M ∧
    (∀ k ∈ ks, 1 ≤ k ∧ k ≤ sr2hbMenuK M) ∧ Nat.log2 E.x.n + 1 ≤ M * (S.dat.t * ks.sum) ∧
    10 ^ 92 * (M * (S.dat.t * ks.sum)) ≤ (10 ^ 92 + 1) * (Nat.log2 E.x.n + 1) + 10 ^ 92 * M
  frame : S.Fr.F = S.dat.frame S.sub
  hI : E.x.n ≤ (incMixDims S.dat.ent.1 S.dat.ent.2).BC ^ S.dat.t
  hRP : S.dat.pts.nRP ≤ (incMixDims S.dat.ent.1 S.dat.ent.2).AC ^ S.dat.t
  hMP : S.dat.pts.nMP ≤ (incMixDims S.dat.ent.1 S.dat.ent.2).AB ^ S.dat.t
  hloc : Sr2lakLocOK S.dat.ent S.dat.loc
  hpts : Sr2lakPtsOK (rootInstOfListInst E.x E.w) S.sub S.dat.ent S.dat.t S.dat.loc S.dat.pts
  /-- Sub-pool decoding (main-approved, option B): `j ↦ (sub j, srk j)` is injective. The
  geometry places name `j` at `srk j · nSub + sub j` (`ModSr2HubRootRe`), so the middle slot is
  `srk j`. The labelling's validity on the frame's edges (formerly `hlab`) is proved by the math
  half (`Sr2hrmLab`, needs the root means). -/
  hsubdec : ∀ j₁ j₂ : Fin E.x.n, S.sub j₁ = S.sub j₂ → S.srk j₁ = S.srk j₂ → j₁ = j₂
  /-- Sub-pool ranks are below `S = 2^{⌊p·log₂ n⌋}`. -/
  hrk : ∀ j : Fin E.x.n, S.srk j < sr2hpySL E.x.n
  /-- **Sub-pool sizes**: every sub-pool has at most `4·N^{1−ν}` names (`N = sr2hpcN n`), so a
  child row's donor mass is within the child `capA` (clause 2 of the root's child size test).
  The RAM half meets it with chunks of `S ≤ 4·N^{1−ν}` names. -/
  hpool : ∀ s : Fin S.nSub, (Finset.univ.filter fun j : Fin E.x.n => S.sub j = s).card ≤
    4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2)
  /-- **Sub-pool count** (agreed with the Out/Bin math, `Sr2hrnSubB`): the RAM cuts each input
  pool into chunks of `2^{⌊p·log₂ n⌋}` names, with `nPools ≤ 16K` and `kThreshNum = 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001`. -/
  hnSub : S.nSub ≤ 64 * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)
  /-- The labelling is pair-level (`sr2lag_etupPair`). -/
  hpair : Sr2lakEtupPair S.sub S.dat.lab
  hdec : ∀ v j, ((rootInstOfListInst E.x E.w).L v j).Nonempty →
    S.Fr.dec ((S.Fr.F.bin (v, S.sub j)).val / S.Fr.nIn) (S.Fr.F.mid v j) = j
  /-- Coefficient bound of the bin products (`BinScale` needs `Bd ≤ 2^{k(log₂ n + 1)}`). -/
  hBd : S.Fr.Bd ≤ 2 ^ (2 * (Nat.log2 E.x.n + 1))
  -- The phase clause is piece-dependent and lives with the pieces (merged route:
  -- `Sr2hpySel.OK2` = `OK ∧ Sr2h2sPhase`, ModSr2Hub2SelOK); `orig` stays a parameter.

/-- The labelling is valid on the frame's edges (`sr2lal_labOK_dat`; formerly `OK.hlab`, now
supplied by the math half). -/
def LabOK : Prop := Sr2lvtLabOK (rootInstOfListInst E.x E.w) S.sub (S.dat.frame S.sub) S.dat.lab

/-! ### The old rectangle/batching clauses, as lemmas -/

namespace OK

variable {S} {nPools : ℕ} {orig : Fin S.nSub → Fin nPools}


theorem redge (_hS : S.OK orig) (k : Fin S.nRect) : ∀ x ∈ (S.rects k).rows,
    S.Fr.outer x.1 = S.Fr.outer x.2 ∧ S.Fr.F.bin x.1 = S.Fr.F.bin x.2 ∧
      S.Fr.F.row x.1 = S.Fr.F.row x.2 ∧ x.1 ≠ x.2 :=
  fun _ hx => sr2hpc_redge _ _ _ _ hx

theorem rtup (hS : S.OK orig) (k : Fin S.nRect) : ∀ x ∈ (S.rects k).rows, ∀ j, S.sub j = x.2.2 →
    ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty →
    j ∈ (S.rects k).cols ∧ S.dat.lab.etup (x.2.1, j, x.1.1, x.1.2) = S.rt k :=
  fun _ hx j hj hL => sr2hpc_rtup _ _ _ _ hS.hpair hx j hj hL

theorem rslab (_hS : S.OK orig) (k : Fin S.nRect) : ∀ x ∈ (S.rects k).rows,
    ∀ (j : Fin E.x.n) (r : Fin E.R), S.sub j = x.2.2 →
    ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty → srRootEyMask E.x (E.readI r) j = true →
    E.readBlk r = x.1.1 → E.readI r ∈ (S.rects k).slab :=
  fun _ hx j r hj hL hm hb => sr2hpc_rslab _ _ _ _ hx j r hj hL hm hb

theorem rcov (hS : S.OK orig) (hlab : S.LabOK) (R D : Fin E.x.n × Fin S.nSub) (j : Fin E.x.n) (hj : S.sub j = D.2)
    (hL : ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty) (hb : S.Fr.F.bin R = S.Fr.F.bin D)
    (hr : S.Fr.F.row R = S.Fr.F.row D) (hne : R ≠ D) : ∃ k, (R, D) ∈ (S.rects k).rows := by
  have hlab : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F,
      S.dat.lab.etup x < S.dat.lab.nT := by
    rw [hS.frame]; exact fun x hx => (hlab x hx).1
  exact sr2hpc_rcov _ _ _ _ hlab R D j hj hL hb hr hne

theorem rtinj (_hS : S.OK orig) : Function.Injective S.rt := fun _ _ h => Fin.ext h

theorem prow (_hS : S.OK orig) (pc : Fin S.nPieces) :
    (S.pieces pc).rows ⊆ (S.rects (S.rk pc)).rows ∧ (S.pieces pc).rows.Nodup ∧
      (S.pieces pc).rows ≠ [] ∧ (S.pieces pc).rows.length ≤ sr2hpcBR (S.rpar (S.rk pc)) :=
  ⟨sr2hpc_piece_rows_sub _, sr2hpc_piece_rows_nodup _,
    sr2hpc_piece_rows_ne (List.get_mem _ _), sr2hpc_piece_rows_len _⟩

theorem pcol (_hS : S.OK orig) (pc : Fin S.nPieces) :
    (S.pieces pc).cols ⊆ (S.rects (S.rk pc)).cols ∧ (S.pieces pc).cols.Nodup :=
  ⟨sr2hpc_piece_cols_sub _, sr2hpc_piece_cols_nodup _⟩




theorem batEx (_hS : S.OK orig) (k : Fin S.nRect) : ∀ x ∈ (S.rects k).rows, ∀ j ∈ (S.rects k).cols,
    ∀ i ∈ (S.rects k).slab,
    ∃ pc, S.rk pc = k ∧ x ∈ (S.pieces pc).rows ∧ j ∈ (S.pieces pc).cols ∧
      i ∈ (S.pieces pc).slab := by
  intro x hx j hj i hi
  obtain ⟨key, hkey, hk1, hxr, hjc, hic⟩ := sr2hpc_batEx (Fr := S.Fr) hx hj hi
  obtain ⟨pc, hpc⟩ := List.mem_iff_get.1 hkey
  refine ⟨pc, ?_, ?_, ?_, ?_⟩
  · show (S.keys.get pc).1 = k; rw [hpc, hk1]
  · show x ∈ (sr2hpcPiece E S.sub S.Fr S.dat.lab (S.keys.get pc)).rows; rw [hpc]; exact hxr
  · show j ∈ (sr2hpcPiece E S.sub S.Fr S.dat.lab (S.keys.get pc)).cols; rw [hpc]; exact hjc
  · show i ∈ (sr2hpcPiece E S.sub S.Fr S.dat.lab (S.keys.get pc)).slab; rw [hpc]; exact hic

theorem batInj (_hS : S.OK orig) (pc₁ pc₂ : Fin S.nPieces) (hk : S.rk pc₁ = S.rk pc₂)
    (x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)) (hx₁ : x ∈ (S.pieces pc₁).rows)
    (hx₂ : x ∈ (S.pieces pc₂).rows) (j : Fin E.x.n) (hj₁ : j ∈ (S.pieces pc₁).cols)
    (hj₂ : j ∈ (S.pieces pc₂).cols) (i : Fin E.x.n) (hi₁ : i ∈ (S.pieces pc₁).slab)
    (hi₂ : i ∈ (S.pieces pc₂).slab) : pc₁ = pc₂ :=
  (sr2hpc_keys_nodup E S.sub S.Fr S.dat.lab).get_inj_iff.1
    (sr2hpc_batInj (List.get_mem _ _) (List.get_mem _ _) hk hx₁ hx₂ hj₁ hj₂ hi₁ hi₂)

theorem rparN (_hS : S.OK orig) (k : Fin S.nRect) :
    (S.rpar k).N = 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) := rfl

theorem rparTail (_hS : S.OK orig) (k : Fin S.nRect) :
    (S.rpar k).tail = true ↔ srTail2 < srExchRate (S.rpar k).N (S.rpar k).e :=
  sr2hpc_par_tail E _

theorem rparF (_hS : S.OK orig) (k : Fin S.nRect) (ht : (S.rpar k).tail = false) :
    let x := srExchRate (S.rpar k).N (S.rpar k).e
    srFamChargedL2 (S.rpar k).f ≤ x ∧ x ≤ srFamStop2 (S.rpar k).f ∧
      srInFamInterval2 (S.rpar k).f x ∧ ∀ g : Fin 6, g < (S.rpar k).f → srFamStop2 g < x :=
  sr2hpc_par_F E _ ht


end OK

end Sr2hpySel

/-- **The selection rule on a geometry**: `G` is the plan of some selection satisfying the rule. -/
def Sr2hpGeo.Sel {E : Sr2PlanEnv} {nPools : ℕ} (rg : Sr2hpRootGeo) (M : ℕ)
    (G : Sr2hpGeo E nPools) : Prop :=
  ∃ (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig ∧
    G = S.geo orig S.Fr.ξ

/-! ## 3. The selection rule gives the geometry hypotheses -/

section Ok

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools)


theorem sr2hpy_frameOK (hS : S.OK orig) (b : Fin S.Fr.F.nOut) :
    (sr2hpxGeo S.Fr S.sub orig S.nPieces S.pieces).FrameOK b := by
  have hF : Sr2lcFrameOK [S.dat.ent] (rootInstOfListInst E.x E.w) S.sub S.Fr.F := by
    rw [hS.frame]
    exact sr2lakf_ok (List.mem_singleton_self _) hS.hI hS.hRP hS.hMP hS.hloc hS.hpts
  have hl : Sr2lnkLocFun S.Fr.F.dims S.Fr.F.Φ := by
    rw [hS.frame]
    exact sr2lakf_locFun _ _ _ _ _ hS.hloc
  exact sr2hpx_frameOK S.Fr S.sub orig S.nPieces S.pieces hF hl hS.hdec b

/-- **`Sel` gives `Ok4`** (per-row bins, fix A). -/
theorem sr2hpy_ok (p : ℕ → Fin nPools) (hS : S.OK orig) (hlab : S.LabOK)
    (hsub : ∀ j : Fin E.x.n, p j.val = orig (S.sub j)) :
    (sr2hpxGeo S.Fr S.sub orig S.nPieces S.pieces).Ok4 p := by
  set G := sr2hpxGeo S.Fr S.sub orig S.nPieces S.pieces with hG
  have hrowE : ∀ pc r', S.Fr.outer (G.pcD pc r') = S.Fr.outer (G.pcR pc r') ∧
      S.Fr.F.bin (G.pcR pc r') = S.Fr.F.bin (G.pcD pc r') ∧
      S.Fr.F.row (G.pcR pc r') = S.Fr.F.row (G.pcD pc r') ∧ G.pcR pc r' ≠ G.pcD pc r' := by
    intro pc r'
    have hmem : (S.pieces pc).rows.get r' ∈ (S.pieces pc).rows := List.get_mem _ _
    obtain ⟨ho, hb, hr, hne⟩ := hS.redge _ _ ((hS.prow pc).1 hmem)
    exact ⟨ho.symm, hb, hr, hne⟩
  refine ⟨hsub, sr2hpy_frameOK S orig hS, fun pc r' => (hrowE pc r').1, fun pc r' => ?_,
    fun _ _ => rfl, ?_, ?_⟩
  · obtain ⟨h1, hb, hr, hne⟩ := hrowE pc r'
    exact (sr2hpx_acc_iff S.Fr S.sub orig S.nPieces S.pieces _ _ _ h1 rfl).2
      ⟨hb.symm, hr.symm, fun h => hne h.symm⟩
  · -- exact cover: existence
    intro b R D j i r hR hD hj hacc hL hey hrb hri
    obtain ⟨hb, hr, hne⟩ :=
      (sr2hpx_acc_iff S.Fr S.sub orig S.nPieces S.pieces b D R hD hR).1 hacc
    obtain ⟨k, hk⟩ := hS.rcov hlab R D j hj hL hb.symm hr.symm (fun h => hne h.symm)
    have hjc := (hS.rtup k _ hk j hj hL).1
    have hi : i ∈ (S.rects k).slab := by
      rw [← hri]; exact hS.rslab k _ hk j r hj hL (by rw [hri]; exact hey) hrb
    obtain ⟨pc, hpk, hxr, hjp, hip⟩ := hS.batEx k _ hk j hjc i hi
    obtain ⟨r', hr'⟩ := List.get_of_mem hxr
    obtain ⟨j', hj'⟩ := List.get_of_mem hjp
    obtain ⟨i', hi'⟩ := List.get_of_mem hip
    exact ⟨pc, r', j', i', by show ((S.pieces pc).rows.get r').1 = R; rw [hr'],
      by show ((S.pieces pc).rows.get r').2 = D; rw [hr'], hj', hi'⟩
  · -- exact cover: uniqueness
    rintro ⟨pc₁, r₁, j₁⟩ ⟨pc₂, r₂, j₂⟩ i₁ i₂ r hp₁ hp₂ hR hD hJ - hI₁ hI₂ - hL
    dsimp only at hp₁ hp₂ hR hD hJ hL hI₁ hI₂ ⊢
    have hi₁ : E.readI r ∈ (S.pieces pc₁).slab := by
      rw [← hI₁]; exact List.get_mem _ _
    have hi₂ : E.readI r ∈ (S.pieces pc₂).slab := by
      rw [← hI₂]; exact List.get_mem _ _
    have hsub₁ : G.sub (G.pcJ pc₁ j₁) = (G.pcD pc₁ r₁).2 := of_decide_eq_true hp₁
    have hx₁ : ((S.pieces pc₁).rows.get r₁) ∈ (S.rects (S.rk pc₁)).rows :=
      (hS.prow pc₁).1 (List.get_mem _ _)
    have hx₂ : ((S.pieces pc₂).rows.get r₂) ∈ (S.rects (S.rk pc₂)).rows :=
      (hS.prow pc₂).1 (List.get_mem _ _)
    have hrow : (S.pieces pc₂).rows.get r₂ = (S.pieces pc₁).rows.get r₁ :=
      Prod.ext hR.symm hD.symm
    rw [hrow] at hx₂
    have hk : S.rk pc₁ = S.rk pc₂ := by
      apply hS.rtinj
      rw [← (hS.rtup _ _ hx₁ _ hsub₁ hL).2, ← (hS.rtup _ _ hx₂ _ hsub₁ hL).2]
    have hpc : pc₁ = pc₂ := hS.batInj pc₁ pc₂ hk ((S.pieces pc₁).rows.get r₁) (List.get_mem _ _)
      (by rw [← hrow]; exact List.get_mem _ _) ((S.pieces pc₁).cols.get j₁) (List.get_mem _ _)
      (by
        have hJ' : (S.pieces pc₁).cols.get j₁ = (S.pieces pc₂).cols.get j₂ := hJ
        rw [hJ']; exact List.get_mem _ _) (E.readI r) hi₁ hi₂
    subst hpc
    have hr : r₁ = r₂ := ((List.nodup_iff_injective_get.1 (hS.prow pc₁).2.1) hrow).symm
    have hj : j₁ = j₂ := (List.nodup_iff_injective_get.1 (hS.pcol pc₁).2) hJ
    subst hr; subst hj; rfl


end Ok

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the root geometry map and the math half (`ModSr2HubRootMath`)

* `Sr2hrmData`: the data of the root geometry map: per block size `M` the root base type
  `ty M` (affine recipe at `srCert2Primary.aff`), hidden digits per block, the estimator scale
  `Dn` and the root tests `T M E nSub sub : Sr2lagTests (sr2hplLay …)` (rational digit functions
  with rational allowances; nonnegative). `D.rg` is the root geometry map
  `sr2lagFD (sr2hplLay (ty M) M n …) M sub ⟨0,_⟩ ⟨0,_⟩ Dn T 0 (0,0,0)`.
* **Pessimistic estimators** (main-approved, replaces the conditional-mean `pe`): per test `i`
  an estimator `U i : List ℕ → ℚ` on digit prefixes (data `D.U`). The root FD's estimator is
  `pe pre = ⌊Dn · Σ_i U_i(pre)/θ_i⌋` for `|pre| < nd` and `⌊Dn · Σ_i T_i(φ)/θ_i⌋` at a full digit
  list (`Sr2hrmData.peQ`); `peB = Dn·#T`.
  `sr2hrm_pe_exists`: these give digits with `pe ≤ peB` (the RAM's greedy choice).
* `sr2hrm_test_le`: at the selected digits (`Sel.OK.pe`), every test is at most
  `θ_i · (#T + 1/Dn)`; needs only `θ_i > 0`.
* `sr2hrm_math : Sr2hrRootMeans D → Sr2hrmLab D → Sr2hrmBridge D → Sr2hpMath D.rg` (proved glue).
-/

namespace APSPResearch.Modular.SharedRows

open Light


/-- **The reindexed root frame datum** (option B, `ModSr2HubRootRe`): the affine datum on the
names `Fin (S·nSub)` (`S = sr2hpySL n`, pool map `j' % nSub`) pulled back along
`j ↦ (srk j % S)·nSub + sub j`. -/
noncomputable def sr2hrmDat (lay : Sr2lakLay) (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hn : 0 < E.x.n) (φ : Sr2lakDig lay) :
    Sr2lakDat E.x.n E.x.n nSub :=
  sr2hreDat (sr2hreE (sr2hpySL_pos E.x.n) sub srk)
    (sr2hreInv (sr2hpySL_pos E.x.n) sub srk ⟨0, hn⟩)
    (sr2lagDat lay M (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) sub srk ⟨0, hn⟩) φ)

/-- **Data of the root geometry map.** -/
structure Sr2hrmData where
  ty : ℕ → Sr2lakTy
  dXb : ℕ → ℕ
  dZb : ℕ → ℕ
  Dn : ℕ
  hDn : 0 < Dn
  T : (M : ℕ) → (E : Sr2PlanEnv) → (nSub : ℕ) → (Fin E.x.n → Fin nSub) → (Fin E.x.n → ℕ) →
    Sr2lagTests (sr2hplLay (ty M) M E.x.n (dXb M) (dZb M))
  hT : ∀ M E nSub sub srk (i : Fin (T M E nSub sub srk).length) φ,
    0 ≤ ((T M E nSub sub srk).get i).1 φ
  /-- Per-test pessimistic estimators on digit prefixes (index `i` of `T`). -/
  U : (M : ℕ) → (E : Sr2PlanEnv) → (nSub : ℕ) → (Fin E.x.n → Fin nSub) → (Fin E.x.n → ℕ) → ℕ →
    List ℕ → ℚ
  /-- `J` reads only mixed-word digits (per block; gives `JT ≤ dX + SP`, `sr2hpl_JT_le`). -/
  hJT : ∀ M, (ty M).nJ ≤ dXb M + (ty M).sp

namespace Sr2hrmData

variable (D : Sr2hrmData)

/-- The root layout at block size `M`, `n` roots. -/
abbrev lay (M n : ℕ) : Sr2lakLay := sr2hplLay (D.ty M) M n (D.dXb M) (D.dZb M)

/-- Number of tests. -/
abbrev nT (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) : ℕ :=
  (D.T M E nSub sub srk).length

/-- The allowance `θ_i`. -/
abbrev th (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (i : Fin (D.nT M E nSub sub srk)) : ℚ := ((D.T M E nSub sub srk).get i).2

/-- Test `i` at full digits. -/
abbrev tv (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (i : Fin (D.nT M E nSub sub srk)) : Sr2lakDig (D.lay M E.x.n) → ℚ := ((D.T M E nSub sub srk).get i).1

/-- The potential of the tests at full digits: `Σ_i T_i(φ)/θ_i`. -/
def potT (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (φ : Sr2lakDig (D.lay M E.x.n)) : ℚ :=
  ∑ i, D.tv M E nSub sub srk i φ / D.th M E nSub sub srk i

/-- The potential of the estimators at a prefix: `Σ_i U_i(pre)/θ_i`. -/
def potU (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (pre : List ℕ) : ℚ :=
  ∑ i : Fin (D.nT M E nSub sub srk), D.U M E nSub sub srk i.val pre / D.th M E nSub sub srk i

/-- The rational estimator value: `potU` on proper prefixes, `potT` (as a conditional mean, i.e.
its value) on full digit lists. -/
def peQ (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (pre : List ℕ) : ℚ :=
  if pre.length < sr2lagND (D.lay M E.x.n) then D.potU M E nSub sub srk pre
  else sr2lakrMeanQ (D.potT M E nSub sub srk) pre

/-- **The root estimator** `⌊Dn · peQ⌋`. -/
def pe (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (pre : List ℕ) : ℕ :=
  ⌊(D.Dn : ℚ) * D.peQ M E nSub sub srk pre⌋₊

/-- **The root geometry map**: the affine family datum on the reindexed names
(`ModSr2HubRootRe`: name `j` at `srk j · nSub + sub j`, middle slot `srk j`), pulled back to the
hub names, with the pessimistic estimator. -/
noncomputable def rg : Sr2hpRootGeo := fun M E nSub sub srk hn =>
  { nd := sr2lagND (D.lay M E.x.n)
    rad := sr2lagRad (D.lay M E.x.n)
    dat := sr2hrmDat (D.lay M E.x.n) M E sub srk hn
    pe := D.pe M E nSub sub srk
    peB := D.Dn * D.nT M E nSub sub srk
    si := 0
    tile := (0, 0, 0) }


/-- The geometry fact `JT ≤ dX + SP` of every root layout (section means need it). -/
theorem lay_JT (M n : ℕ) : (D.lay M n).JT ≤ (D.lay M n).dX + (D.lay M n).SP :=
  sr2hpl_JT_le (D.hJT M)

end Sr2hrmData

/-- **Sub-pool size bound** (`Sel.OK.hpool`): every sub-pool has at most `4·N^{1−ν}` names. -/
def Sr2hrmPool (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) : Prop :=
  ∀ s : Fin nSub, (Finset.univ.filter fun j : Fin E.x.n => sub j = s).card ≤
    4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2)

/-- **Estimator obligations** at `(M, E, sub)`: positive allowances, `U_i` dominates `T_i` at
full digits, `U_i` is a supermartingale over the next digit, and the initial potential is at most
`#T`. -/
def Sr2hrmEst (D : Sr2hrmData) (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ)
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) : Prop :=
  (∀ i, 0 < D.th M E nSub sub srk i) ∧
  (∀ i φ, D.tv M E nSub sub srk i φ ≤ D.U M E nSub sub srk i.val (sr2lcDigits φ)) ∧
  (∀ i : Fin (D.nT M E nSub sub srk), ∀ pre : List ℕ, pre.length < sr2lagND (D.lay M E.x.n) →
    (∀ x ∈ pre, x < sr2lagRad (D.lay M E.x.n)) →
    ∑ d ∈ Finset.range (sr2lagRad (D.lay M E.x.n)), D.U M E nSub sub srk i.val (pre ++ [d]) ≤
      (sr2lagRad (D.lay M E.x.n) : ℚ) * D.U M E nSub sub srk i.val pre) ∧
  D.potU M E nSub sub srk [] ≤ D.nT M E nSub sub srk

def Sr2hrRootMeans (D : Sr2hrmData) : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ), Sr2hrmPool E sub → Sr2hrmEst D M E nSub sub srk

/-- The conditional mean at a full digit list is the value. -/
theorem sr2hrm_meanQ_full {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (φ : Fin nd → Fin rad) :
    sr2lakrMeanQ f (sr2lcDigits φ) = f φ := by
  have h := sr2lce_final (fun φ => (f φ : ℝ)) φ
  rw [← sr2lakr_mean_cast] at h
  exact_mod_cast h

/-- The estimator at a full digit list is `⌊Dn · potT⌋`. -/
theorem sr2hrm_pe_full (D : Sr2hrmData) (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ)
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (φ : Sr2lakDig (D.lay M E.x.n)) :
    D.pe M E nSub sub srk (sr2lcDigits φ) = ⌊(D.Dn : ℚ) * D.potT M E nSub sub srk φ⌋₊ := by
  unfold Sr2hrmData.pe Sr2hrmData.peQ
  rw [if_neg (by rw [sr2lce_digits_length]; exact lt_irrefl _), sr2hrm_meanQ_full]

/-- `⌊Dn·x⌋ ≤ Dn·m` gives `x < m + 1/Dn`. -/
theorem sr2hrm_floor_lt {Dn m : ℕ} (hD : 0 < Dn) {x : ℚ} (h : ⌊(Dn : ℚ) * x⌋₊ ≤ Dn * m) :
    x < m + 1 / Dn := by
  have hD' : (0 : ℚ) < Dn := by exact_mod_cast hD
  have h1 := Nat.lt_floor_add_one ((Dn : ℚ) * x)
  have h2 : ((⌊(Dn : ℚ) * x⌋₊ : ℕ) : ℚ) ≤ ((Dn * m : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at h2
  have : (Dn : ℚ) * x < Dn * (m + 1 / Dn) := by
    rw [mul_add, mul_one_div_cancel hD'.ne']; linarith
  exact lt_of_mul_lt_mul_left this hD'.le

/-- **Test bounds at the selected digits**: `T_i(φ) ≤ θ_i (#T + 1/Dn)`, given only `θ_i > 0`. -/
theorem sr2hrm_test_le (D : Sr2hrmData) {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E D.rg M)
    {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hθ : ∀ i : Fin (D.T M E S.nSub S.sub S.srk).length, 0 < ((D.T M E S.nSub S.sub S.srk).get i).2)
    (i : Fin (D.T M E S.nSub S.sub S.srk).length) :
    ((((D.T M E S.nSub S.sub S.srk).get i).1 S.φ : ℚ) : ℝ) ≤
      (((D.T M E S.nSub S.sub S.srk).get i).2 : ℝ) *
        ((D.T M E S.nSub S.sub S.srk).length + 1 / (D.Dn : ℝ)) := by
  have hpe : ⌊(D.Dn : ℚ) * D.potT M E S.nSub S.sub S.srk S.φ⌋₊ ≤ D.Dn * D.nT M E S.nSub S.sub S.srk := by
    rw [← sr2hrm_pe_full D M E S.nSub S.sub S.srk S.φ]; exact hS.pe
  have hpot := sr2hrm_floor_lt D.hDn hpe
  have hle : D.tv M E S.nSub S.sub S.srk i S.φ / D.th M E S.nSub S.sub S.srk i ≤
      D.potT M E S.nSub S.sub S.srk S.φ :=
    Finset.single_le_sum (f := fun i => D.tv M E S.nSub S.sub S.srk i S.φ / D.th M E S.nSub S.sub S.srk i)
      (fun j _ => div_nonneg (D.hT M E S.nSub S.sub S.srk j S.φ) (hθ j).le) (Finset.mem_univ i)
  have hq : ((D.T M E S.nSub S.sub S.srk).get i).1 S.φ ≤
      ((D.T M E S.nSub S.sub S.srk).get i).2 * ((D.T M E S.nSub S.sub S.srk).length + 1 / (D.Dn : ℚ)) := by
    have := (div_le_iff₀ (hθ i)).1 (hle.trans hpot.le)
    rw [mul_comm]; exact this
  have h2 := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at h2
  exact h2

theorem sr2hrm_rad_pos (lay : Sr2lakLay) : 0 < sr2lagRad lay := by
  unfold sr2lagRad; exact Nat.mul_pos (by norm_num) (Nat.factorial_pos _)



/-! ### Conditional means are exact estimators -/

theorem sr2hrm_digits_inj {nd rad : ℕ} {φ ψ : Fin nd → Fin rad}
    (h : sr2lcDigits φ = sr2lcDigits ψ) : φ = ψ := by
  have := List.ofFn_injective h
  funext s
  exact Fin.ext (congrFun this s)

/-- A valid prefix of length `nd − m` has `rad^m` completions. -/
theorem sr2hrm_ext_card {nd rad : ℕ} (hrad : 0 < rad) (m : ℕ) : ∀ pre : List ℕ,
    pre.length + m = nd → (∀ x ∈ pre, x < rad) → (sr2lceExt nd rad pre).card = rad ^ m := by
  induction m with
  | zero =>
    intro pre hl hv
    have hne := sr2lce_ext_nonempty (nd := nd) hrad pre (by omega) hv
    refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) (by simpa using hne.card_pos)
    simp only [sr2lceExt, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have e1 : pre = sr2lcDigits a := ha.eq_of_length (by rw [sr2lce_digits_length]; omega)
    have e2 : pre = sr2lcDigits b := hb.eq_of_length (by rw [sr2lce_digits_length]; omega)
    exact sr2hrm_digits_inj (e1.symm.trans e2)
  | succ m ih =>
    intro pre hl hv
    rw [sr2lce_ext_split pre (by omega), Finset.card_biUnion (sr2lce_ext_disj pre)]
    have : ∀ d ∈ Finset.range rad, (sr2lceExt nd rad (pre ++ [d])).card = rad ^ m := by
      intro d hd
      refine ih _ (by simp; omega) ?_
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hv x hx
      · rw [List.mem_singleton.1 hx]; exact Finset.mem_range.1 hd
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ,
      mul_comm]

/-- **The conditional mean is a martingale**: `Σ_{d<rad} mean(pre++[d]) = rad · mean(pre)`. -/
theorem sr2hrm_meanQ_split {nd rad : ℕ} (hrad : 0 < rad) (f : (Fin nd → Fin rad) → ℚ)
    (pre : List ℕ) (hlen : pre.length < nd) (hv : ∀ x ∈ pre, x < rad) :
    ∑ d ∈ Finset.range rad, sr2lakrMeanQ f (pre ++ [d]) = (rad : ℚ) * sr2lakrMeanQ f pre := by
  obtain ⟨m, hm⟩ : ∃ m, pre.length + (m + 1) = nd := ⟨nd - pre.length - 1, by omega⟩
  have hc : (sr2lceExt nd rad pre).card = rad ^ (m + 1) := sr2hrm_ext_card hrad _ pre hm hv
  have hcd : ∀ d ∈ Finset.range rad, (sr2lceExt nd rad (pre ++ [d])).card = rad ^ m := by
    intro d hd
    refine sr2hrm_ext_card hrad m _ (by simp; omega) ?_
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hv x hx
    · rw [List.mem_singleton.1 hx]; exact Finset.mem_range.1 hd
  unfold sr2lakrMeanQ
  rw [Finset.sum_congr rfl fun d hd => by rw [hcd d hd], ← Finset.sum_div, hc,
    ← Finset.sum_biUnion (sr2lce_ext_disj pre), ← sr2lce_ext_split pre hlen]
  have hr : (0 : ℚ) < rad := by exact_mod_cast hrad
  push_cast
  rw [pow_succ]
  field_simp

/-- The conditional mean at the empty prefix is the mean. -/
theorem sr2hrm_meanQ_nil {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ f [] = (∑ φ, f φ) / (Fintype.card (Fin nd → Fin rad) : ℚ) := by
  have : sr2lceExt nd rad [] = Finset.univ := by ext φ; simp [sr2lceExt]
  simp [sr2lakrMeanQ, this]

/-- **Conditional-mean estimators**: if every `U_i` is the conditional mean of `T_i`, the
allowances are positive and every mean is within its allowance, the obligations hold. -/
theorem sr2hrm_est_of_mean (D : Sr2hrmData) {M : ℕ} {E : Sr2PlanEnv} {nSub : ℕ}
    {sub : Fin E.x.n → Fin nSub} {srk : Fin E.x.n → ℕ}
    (hU : ∀ (i : Fin (D.nT M E nSub sub srk)) pre,
      D.U M E nSub sub srk i.val pre = sr2lakrMeanQ (D.tv M E nSub sub srk i) pre)
    (hθ : ∀ i, 0 < D.th M E nSub sub srk i)
    (hm : ∀ i, sr2lakrMeanQ (D.tv M E nSub sub srk i) [] ≤ D.th M E nSub sub srk i) :
    Sr2hrmEst D M E nSub sub srk := by
  refine ⟨hθ, fun i φ => by rw [hU, sr2hrm_meanQ_full], fun i pre hl hv => ?_, ?_⟩
  · simp only [hU]
    exact (sr2hrm_meanQ_split (sr2hrm_rad_pos _) _ pre hl hv).le
  · unfold Sr2hrmData.potU
    calc ∑ i : Fin (D.nT M E nSub sub srk), D.U M E nSub sub srk i.val [] / D.th M E nSub sub srk i
        ≤ ∑ _i : Fin (D.nT M E nSub sub srk), (1 : ℚ) :=
          Finset.sum_le_sum fun i _ => by
            rw [hU, div_le_one (hθ i)]; exact hm i
      _ = D.nT M E nSub sub srk := by simp

def Sr2hrmLab (D : Sr2hrmData) : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ (E : Sr2PlanEnv) (S : Sr2hpySel E D.rg M) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools), S.OK orig →
      (∀ i : Fin (D.T M E S.nSub S.sub S.srk).length,
        ((((D.T M E S.nSub S.sub S.srk).get i).1 S.φ : ℚ) : ℝ) ≤
          (((D.T M E S.nSub S.sub S.srk).get i).2 : ℝ) *
            ((D.T M E S.nSub S.sub S.srk).length + 1 / (D.Dn : ℝ))) →
      S.LabOK



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the concrete root type (`ModSr2HubRootTy`)

Prefix `sr2hrt`. The root base type at block size `M` is the affine recipe type of piece C
(`sr2lakTyA`, `sr2lakTyR`) at the root affine layout `srCert2Primary.aff`:

* template `fac = .sparse sr2hplA 1` (the primary menu at block length `M`, `sr2hpl_menu`);
* widths at the shorter block length `bw = M − ⌊M/10^93⌋` (`sr2hrtBw = sr2hplBw`, fix F1), so every
  capacity-versus-load fit has `⌊M/10^93⌋·rate` spare bits; the block count `nB` counts `bw`-bit
  blocks (`bw·nB ≥ log₂ n + 1`, so the row word has no overflow), the crossing count is at most
  `(1 + 10⁻⁷)·log₂ N` (ModSr2HubRootTail);
* hidden digits per block `dXb = sr2lakrDX aff bw`, `dZb = sr2lakrDZ aff bw`.

Proved: `sr2hrt_fac` (rfl), `sr2hrt_nJ_le` (`nJ ≤ dXb + sp`), `sr2hrt_nO_le` (`nO ≤ M`),
`sr2hrt_apt_le` (`ap + tp ≤ M`), `sr2hrt_dZ_le` (`dZb ≤ rho`), and
`sr2hrt_layOK`: `Sr2lagLayOK (sr2hplLay (sr2hrtTy M) M n dXb dZb) M` **from the per-type record
conditions** `Sr2lakroRecC (sr2hrtTy0 M) M`.

Route (piece C's message): `sr2lakrc_num` with the
dims of `sr2hplA` at `M` (from `sr2hr_calls`) in place of `sr2lakst_ex_rates`, spare
`g = M − bw = ⌊M/10^93⌋`, names bound `sr2lakry_norb_le` + `sr2lakrc_phi`. Caveat:
`sr2lakry_section` wants `⌊bw·q⌋ = bw·q` for the site rates; with `bw = M − ⌊M/10^93⌋` that is
false in general, so the record bound must absorb the floors with the spare bits instead.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Width block length of the root: `M − ⌊M/10^93⌋` (F1, `= sr2hplBw M`). -/
def sr2hrtBw (M : ℕ) : ℕ := sr2hplBw M

theorem sr2hrt_bw_le (M : ℕ) : sr2hrtBw M ≤ M := sr2hpl_bw_le M


/-- `bw = M − ⌊M/10^93⌋` as an equation with `bw + ⌊M/10^93⌋ = M`. -/
theorem sr2hrt_bw_add (M : ℕ) : sr2hrtBw M + M / 10 ^ 93 = M := by
  have h := sr2hpl_bw_gap M; have := sr2hpl_bw_le M
  unfold sr2hrtBw; omega

/-- **Root base type without records.** -/
noncomputable def sr2hrtTy0 (M : ℕ) : Sr2lakTy :=
  sr2lakTyA srCert2Primary.aff (sr2hrtBw M) srCert2Primary.powers (1 - srCert2.p) 1 false
    (.sparse sr2hplA 1)

/-- **Root base type** (records `sr2lakrrRec` at base `M`). -/
noncomputable def sr2hrtTy (M : ℕ) : Sr2lakTy := sr2lakTyR (sr2hrtTy0 M) M

/-- Hidden mixed-word digits per root block. -/
def sr2hrtDXb (M : ℕ) : ℕ := sr2lakrDX srCert2Primary.aff (sr2hrtBw M)

/-- Hidden pure digits per root block. -/
def sr2hrtDZb (M : ℕ) : ℕ := sr2lakrDZ srCert2Primary.aff (sr2hrtBw M)

def Sr2hrtRecC : Prop := ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2lakroRecC (sr2hrtTy0 M) M

theorem sr2hrt_fac (M : ℕ) : (sr2hrtTy M).fac = .sparse sr2hplA 1 := rfl

theorem sr2hrt_dense (M : ℕ) : (sr2hrtTy M).dense = false := rfl

/-- `J` reads only mixed-word digits. -/
theorem sr2hrt_nJ_le (M : ℕ) : (sr2hrtTy M).nJ ≤ sr2hrtDXb M + (sr2hrtTy M).sp := by
  simp only [sr2hrtTy, sr2hrtTy0, sr2lakTyR, sr2lakTyA, sr2hrtDXb, sr2lakrSp]
  omega

theorem sr2hrt_W_le (bw : ℕ) {q : ℚ} (_hq0 : 0 ≤ q) (hq : q ≤ 1) : sr2lakrW bw q ≤ bw := by
  unfold sr2lakrW
  have : (bw : ℚ) * q ≤ bw := by
    calc (bw : ℚ) * q ≤ bw * 1 := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = bw := mul_one _
  have h := Nat.floor_le_floor (R := ℚ) this
  rwa [Nat.floor_natCast] at h

theorem sr2hrt_W_add_le (bw : ℕ) {q r : ℚ} (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hqr : q + r ≤ 1) :
    sr2lakrW bw q + sr2lakrW bw r ≤ bw := by
  unfold sr2lakrW
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) bw) hq0)
  have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) bw) hr0)
  have h3 : ((⌊(bw : ℚ) * q⌋₊ + ⌊(bw : ℚ) * r⌋₊ : ℕ) : ℚ) ≤ bw := by
    push_cast
    calc (⌊(bw : ℚ) * q⌋₊ : ℚ) + ⌊(bw : ℚ) * r⌋₊ ≤ bw * q + bw * r := add_le_add h1 h2
      _ = bw * (q + r) := by ring
      _ ≤ bw * 1 := mul_le_mul_of_nonneg_left hqr (Nat.cast_nonneg _)
      _ = bw := mul_one _
  exact_mod_cast h3

/-- `ap + tp ≤ M`. -/
theorem sr2hrt_apt_le (M : ℕ) : (sr2hrtTy M).ap + (sr2hrtTy M).tp ≤ M := by
  show sr2lakrAp srCert2Primary.aff (sr2hrtBw M) + sr2lakrTp srCert2Primary.aff (sr2hrtBw M) ≤ M
  unfold sr2lakrAp sr2lakrTp
  refine (sr2hrt_W_add_le _ ?_ ?_ ?_).trans (sr2hrt_bw_le M) <;>
    norm_num [srCert2Primary]

/-- A list sum of floors is at most the floor of the sum. -/
theorem sr2hrt_masks_len_le (bw : ℕ) (sites : List (ℕ × ℚ)) (h0 : ∀ s ∈ sites, 0 ≤ s.2) :
    ((sr2lakrMasks bw sites).length : ℚ) ≤ bw * (sites.map Prod.snd).sum := by
  rw [sr2lakry_masks_len]
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have hs := h0 s (List.mem_cons_self ..)
    have := ih fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) bw) hs)
    unfold sr2lakrW
    rw [mul_add]
    exact add_le_add hf this

/-- `nO ≤ M` (the O-site masses sum to less than `1`). -/
theorem sr2hrt_nO_le (M : ℕ) : (sr2hrtTy M).nO ≤ M := by
  show (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length ≤ M
  have h := sr2hrt_masks_len_le (sr2hrtBw M) srCert2Primary.aff.O.sites (by
    intro s hs; simp [srCert2Primary] at hs; rcases hs with h | h | h | h | h <;> rw [h] <;> norm_num)
  have hs : (srCert2Primary.aff.O.sites.map Prod.snd).sum ≤ 1 := by norm_num [srCert2Primary]
  have h2 : ((sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length : ℚ) ≤ sr2hrtBw M := by
    refine h.trans ?_
    calc (sr2hrtBw M : ℚ) * _ ≤ sr2hrtBw M * 1 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = _ := mul_one _
  have : (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length ≤ sr2hrtBw M := by exact_mod_cast h2
  exact this.trans (sr2hrt_bw_le M)

/-- `dZb ≤ rho` (from `z ≤ ρ`). -/
theorem sr2hrt_dZ_le (M : ℕ) : sr2hrtDZb M ≤ (sr2hrtTy M).rho := by
  show sr2lakrDZ srCert2Primary.aff (sr2hrtBw M) ≤ sr2lakrRho srCert2Primary.aff (sr2hrtBw M)
  unfold sr2lakrDZ sr2lakrRho
  refine (Nat.log_le_clog _ _).trans (Nat.clog_mono_right _ (Nat.pow_le_pow_right two_pos ?_))
  unfold sr2lakrW
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_left (by norm_num [srCert2Primary]) (Nat.cast_nonneg _)

/-- Root masks are `< 2^17`. -/
theorem sr2hrt_mask_lt (M : ℕ) :
    ∀ m ∈ (sr2hrtTy M).fM ++ (sr2hrtTy M).oM, m < 2 ^ 17 := by
  intro m hm
  simp only [sr2hrtTy, sr2hrtTy0, sr2lakTyR, sr2lakTyA, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h | h <;> rw [h] <;> norm_num
  · obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h <;> rw [h] <;> norm_num

/-- **Layout admissibility of every root layout** from the record conditions. -/
theorem sr2hrt_layOK {M : ℕ} (hR : Sr2lakroRecC (sr2hrtTy0 M) M) (n : ℕ) :
    Sr2lagLayOK (sr2hplLay (sr2hrtTy M) M n (sr2hrtDXb M) (sr2hrtDZb M)) M where
  t_pos := sr2hpl_t_pos M n
  rho_ge := by
    unfold Sr2lakLay.RHO
    rw [sr2hpl_tot]
    exact Nat.mul_le_mul_left _ (sr2hrt_dZ_le M)
  blkTy_lt := fun _ _ => Nat.zero_lt_one
  mask_lt := fun _ _ m hm => sr2hrt_mask_lt M m hm
  rec_ok := fun _ _ i _ => sr2lakro_recR (sr2hrtTy0 M) M hR i

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the concrete root data `D` (`ModSr2HubRootData`)

Prefix `sr2hrd`.

* root type `sr2hrtTy M` (`ModSr2HubRootTy`), hidden digits `sr2hrtDXb/DZb`, `Dn = 1`;
* **the root tests** `sr2hrdT M E nSub sub` (6 tests, all rational, all values `≥ 0`):

  | i | test | allowance θ_i | kind |
  |---|------|---------------|------|
  | 0 | main class `sr2lattCls (u₀) (sr2lattW lay root sub) 0`, `u₀ = powers.1` (base power `u`, not `u+1`) | `sr2hrdTh` = mean (1 if 0) | exact-mean |
  | 1 | pure class `sr2lattCls (u₁) (sr2lattW …) 1`, `u₁ = powers.2` | `sr2hrdTh` | exact-mean |
  | 2 | P-injectivity `sr2ltpiT` (forces the rank bound `hrk`, hence `hlab`) | 1/9 | threshold |
  | 3 | `nOut` of the frame | `sr2hrdTh3 = 1 + 2·NInvS·2^{17 mF}/17^{dX}` (Burnside) | closed form |
  | 4 | indicator: some tuple with nonempty rows is tail with `x > 1 + 10⁻⁷` | 1/9 | threshold |
  | 5 | indicator: some non-tail tuple with nonempty rows breaks a child size bound | 1/9 | threshold |

  (The former test 4, the largest bin size, is dropped: it holds pointwise, ModSr2HubRootBinP/N.)
  The estimators `U_i` (`sr2hrdU`) are the conditional means of the tests (exact estimators,
  `sr2hrm_est_of_mean`). At the selected digits (`sr2hrm_test_le`, `#T = 6`, `Dn = 1`) every test
  is `≤ 7 θ_i`; threshold tests are then `≤ 7/9 < 1`, i.e. `0`.
* `sr2hrd_hlab`: at the selected digits the label hypotheses `hlab ∧ RpOK` hold, given the layout
  record conditions and **`hdec` for `sub`** (see the note below).

**`hdec` is NOT automatic for the root sub-pools.** `sr2lal_labOK_dat` needs
`∀ j₁ j₂, sub j₁ = sub j₂ → j₁ / nSub = j₂ / nSub → j₁ = j₂`. Counterexample for an arbitrary
`sub`: `n = nSub = 2`, `sub ≡ 0`; then `j / 2 = 0` for both names and `sub 0 = sub 1`, but
`0 ≠ 1`. It holds when `sub` is injective (e.g. `nSub = n`, `sub = id`, `orig = p`), or when
names are laid out as `j = nSub·k + sub j`. Since the planner chooses `sub`, the fix is a clause
`hdec` in `Sel.OK` (RAM half establishes it by its choice of `sub`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The root layout at block size `M`, `n` roots. -/
noncomputable abbrev sr2hrdLay (M n : ℕ) : Sr2lakLay :=
  sr2hplLay (sr2hrtTy M) M n (sr2hrtDXb M) (sr2hrtDZb M)

/-- Exact rational mean of a digit function. -/
noncomputable def sr2hrdMean {lay : Sr2lakLay} (f : Sr2lakDig lay → ℚ) : ℚ :=
  (∑ φ, f φ) / (Fintype.card (Sr2lakDig lay) : ℚ)

theorem sr2hrd_mean_nonneg {lay : Sr2lakLay} {f : Sr2lakDig lay → ℚ} (hf : ∀ φ, 0 ≤ f φ) :
    0 ≤ sr2hrdMean f := by
  unfold sr2hrdMean
  exact div_nonneg (sum_nonneg fun φ _ => hf φ) (Nat.cast_nonneg _)

/-- **Exact-mean allowance**: the mean, or `1` if the mean is `0`. -/
noncomputable def sr2hrdTh {lay : Sr2lakLay} (f : Sr2lakDig lay → ℚ) : ℚ :=
  if sr2hrdMean f = 0 then 1 else sr2hrdMean f

/-- A nonnegative digit function with mean `0` vanishes. -/
theorem sr2hrd_mean_zero {lay : Sr2lakLay} {f : Sr2lakDig lay → ℚ} (hf : ∀ φ, 0 ≤ f φ)
    (h0 : sr2hrdMean f = 0) (φ : Sr2lakDig lay) : f φ = 0 := by
  unfold sr2hrdMean at h0
  have hc : (0 : ℚ) < (Fintype.card (Sr2lakDig lay) : ℚ) := by
    have : 0 < Fintype.card (Sr2lakDig lay) := Fintype.card_pos_iff.mpr ⟨φ⟩
    exact_mod_cast this
  rw [div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · exact (sum_eq_zero_iff_of_nonneg fun φ _ => hf φ).1 h0 φ (mem_univ φ)
  · exact absurd h0 hc.ne'

/-- `f φ ≤ c · θ` from `f φ ≤ c · sr2hrdTh f` sharpens to `f φ ≤ c · mean`. -/
theorem sr2hrd_le_mean_of_th {lay : Sr2lakLay} {f : Sr2lakDig lay → ℚ} (hf : ∀ φ, 0 ≤ f φ)
    {c : ℚ} (_hc : 0 ≤ c) {φ : Sr2lakDig lay} (h : f φ ≤ c * sr2hrdTh f) :
    f φ ≤ c * sr2hrdMean f := by
  unfold sr2hrdTh at h
  by_cases h0 : sr2hrdMean f = 0
  · rw [sr2hrd_mean_zero hf h0 φ, h0]; simp
  · rwa [if_neg h0] at h

theorem sr2hrd_mean_cast {lay : Sr2lakLay} (f : Sr2lakDig lay → ℚ) :
    (∑ φ, ((f φ : ℚ) : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) = ((sr2hrdMean f : ℚ) : ℝ) := by
  unfold sr2hrdMean; push_cast; rfl

/-! ## 1. Frame-level quantities -/

section Frame

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
  (F : Sr2lcFrame E.x.n E.x.n nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Outer bin index of a point (as `Sr2hpxFr.outer`, without the range proof). -/
def sr2hrdOuter (P : Fin E.x.n × Fin nSub) : ℕ := (F.bin P).val / (F.dims.ACU ^ F.t)

/-- Rows of tuple `τ` (the body of `sr2hpcRows`, on a bare frame). -/
def sr2hrdRows (τ : ℕ) : List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  (sr2hpcPts E ×ˢ sr2hpcPts E).filter fun x =>
    decide (F.bin x.1 = F.bin x.2 ∧ F.row x.1 = F.row x.2 ∧ x.1 ≠ x.2 ∧
      ∃ j : Fin E.x.n, sr2hpcEn E sub x.2 j = true ∧ lab.etup (x.2.1, j, x.1.1, x.1.2) = τ)

theorem sr2hrd_rows_eq (Fr : Sr2hpxFr E nSub) (τ : ℕ) :
    sr2hpcRows E sub Fr lab τ = sr2hrdRows E sub Fr.F lab τ := rfl

/-- Columns of tuple `τ`. -/
def sr2hrdCols (τ : ℕ) : List (Fin E.x.n) :=
  (List.finRange E.x.n).filter fun j => (sr2hrdRows E sub F lab τ).any fun x => sr2hpcEn E sub x.2 j

/-- Slab of tuple `τ`. -/
def sr2hrdSlab (τ : ℕ) : List (Fin E.x.n) :=
  (List.finRange E.x.n).filter fun i => (sr2hrdRows E sub F lab τ).any fun x =>
    decide (∃ r : Fin E.R, E.readBlk r = x.1.1 ∧ E.readI r = i)



/-- Size of outer bin `b`: `#queries + nRow + nMid + totalL + #donors`. -/
def sr2hrdBinSize (b : ℕ) : ℕ :=
  ((univ : Finset (Fin E.R × Fin nSub)).filter fun q =>
      sr2hrdOuter E F (E.readBlk q.1, q.2) = b).card +
    F.nRow + F.nMid +
    (∑ v : Fin E.x.n, ∑ j : Fin E.x.n,
      if sr2hrdOuter E F (v, sub j) = b then ((rootInstOfListInst E.x E.w).L v j).card else 0) +
    ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
      ((rootInstOfListInst E.x E.w).L c.1 c.2).Nonempty ∧ sr2hrdOuter E F (c.1, sub c.2) = b).card


/-- Child base `N` and family parameters of tuple `τ` (the canonical rule). -/
abbrev sr2hrdPar (τ : ℕ) : Sr2hpyPar E := sr2hpcPar E (lab.sig τ)

/-- **Bad tail tuple**: nonempty rows, tail, and `x > 1 + 10⁻⁷` (F1: the crossing count can exceed
`log₂ N` by `9·10⁻⁹·log₂ n`, so the threshold is `1 + 10⁻⁷`). -/
def sr2hrdTailBad (τ : ℕ) : Prop :=
  sr2hrdRows E sub F lab τ ≠ [] ∧ (sr2hrdPar E lab τ).tail = true ∧
    1 + 1 / 10 ^ 7 < srExchRate (sr2hrdPar E lab τ).N (sr2hrdPar E lab τ).e

/-- Donor `L` mass of a row restricted to the tuple's columns. -/
def sr2hrdRowMass (τ : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : ℕ :=
  ((sr2hrdCols E sub F lab τ).map fun j =>
    if sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0).sum

/-- Slab half `h` of tuple `τ` (a piece's slab, `sr2hpcSlabH`). -/
def sr2hrdSlabH (τ h : ℕ) : List (Fin E.x.n) :=
  (sr2hrdSlab E sub F lab τ).filter fun i => decide (i.val % 2 = h)


/-- Receiver `E` count of a row on slab half `h` of the tuple. -/
def sr2hrdRowE (τ h : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : ℕ :=
  ((sr2hrdSlabH E sub F lab τ h).map fun i => ((rootInstOfListInst E.x E.w).E x.1.1 i).card).sum

/-- **Child size bounds** of a non-tail tuple (`SrChildCallPre2` of its pieces: child names =
slab half, child `capA` = row donor mass, child `capB` = receiver `E` count per row over the
slab half). With slab halves and the sub-pool bound `Sr2hrmPool` these hold at every digit
vector (`ModSr2HubRootChild`), so test 6 vanishes. -/
def sr2hrdChildOK (τ : ℕ) : Prop :=
  (∀ h < 2, (sr2hrdSlabH E sub F lab τ h).length ≤
      4 * srExpSizeExact (sr2hpcN E.x.n) (1 + srJ2)) ∧
    (∀ x ∈ sr2hrdRows E sub F lab τ,
      sr2hrdRowMass E sub F lab τ x ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2)) ∧
    (∀ h < 2, ∀ x ∈ sr2hrdRows E sub F lab τ,
      sr2hrdRowE E sub F lab τ h x ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 + srJ2))

/-- **Bad child tuple**: nonempty rows, non-tail, child sizes broken. -/
def sr2hrdChildBad (τ : ℕ) : Prop :=
  sr2hrdRows E sub F lab τ ≠ [] ∧ (sr2hrdPar E lab τ).tail = false ∧
    ¬ sr2hrdChildOK E sub F lab τ

end Frame

/-! ## 2. The tests -/

section Tests

variable (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)

/-- The frame datum of the root at digits `φ` (the reindexed datum `sr2hrmDat`, middle slot
`srk j`). -/
noncomputable def sr2hrdDat (hn : 0 < E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    Sr2lakDat E.x.n E.x.n nSub :=
  sr2hrmDat (sr2hrdLay M E.x.n) M E sub srk hn φ

/-- Test 0/1: the class test of population `p` (`u = powers.1` main, `powers.2` pure). -/
noncomputable def sr2hrdCls (p : ℕ) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : ℚ :=
  sr2lattCls (fun _ => if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2)
    (sr2lattW (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) sub) p φ

/-- Test 3: the number of outer bins. -/
noncomputable def sr2hrdOut (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : ℚ :=
  if hn : 0 < E.x.n then (((sr2hrdDat M E sub srk hn φ).frame sub).nOut : ℚ) else 0

open Classical in
/-- Test 4: indicator of a bad tail tuple. -/
noncomputable def sr2hrdTail (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : ℚ :=
  if hn : 0 < E.x.n then
    (if ∃ τ < (sr2hrdDat M E sub srk hn φ).lab.nT, sr2hrdTailBad E sub
        ((sr2hrdDat M E sub srk hn φ).frame sub) (sr2hrdDat M E sub srk hn φ).lab τ then 1 else 0)
  else 0

open Classical in
/-- Test 5: indicator of a bad child tuple. -/
noncomputable def sr2hrdChild (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : ℚ :=
  if hn : 0 < E.x.n then
    (if ∃ τ < (sr2hrdDat M E sub srk hn φ).lab.nT, sr2hrdChildBad E sub
        ((sr2hrdDat M E sub srk hn φ).frame sub) (sr2hrdDat M E sub srk hn φ).lab τ then 1 else 0)
  else 0

/-- **Allowance of test 3** (closed form, Burnside; Out/Bin math): `1 + 2·NInvS·2^{17 mF}/17^{dX}`
(the `1` is the `max 1` of `nOut`). -/
noncomputable def sr2hrdTh3 (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) : ℚ :=
  1 + 2 * (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℚ) * 2 ^ (17 * (sr2hrdLay M E.x.n).mF) /
    17 ^ (sr2hrdLay M E.x.n).dX

theorem sr2hrd_th3_pos (M : ℕ) (E : Sr2PlanEnv) (nSub : ℕ) : 0 < sr2hrdTh3 M E nSub := by
  unfold sr2hrdTh3; positivity

/-- **The root tests.** Class tests have allowance `sr2hrdTh` (the exact mean, or `1` if the
mean is `0`): the main-class mean is `≈ N^{y+t−gain} = N^{−0.037} ≪ 1`, so `mean + 1` would lose
`n^{0.037}` in the debit moment. -/
noncomputable def sr2hrdT : Sr2lagTests (sr2hrdLay M E.x.n) :=
  [(sr2hrdCls M E sub 0, sr2hrdTh (sr2hrdCls M E sub 0)),
   (sr2hrdCls M E sub 1, sr2hrdTh (sr2hrdCls M E sub 1)),
   (sr2ltpiT, 1 / 9),
   (sr2hrdOut M E sub srk, sr2hrdTh3 M E nSub),
   (sr2hrdTail M E sub srk, 1 / 9),
   (sr2hrdChild M E sub srk, 1 / 9)]

theorem sr2hrdT_len : (sr2hrdT M E sub srk).length = 6 := rfl

/-- **The estimators**: the conditional means of the tests. -/
noncomputable def sr2hrdU (i : ℕ) (pre : List ℕ) : ℚ :=
  if h : i < (sr2hrdT M E sub srk).length then sr2lakrMeanQ ((sr2hrdT M E sub srk).get ⟨i, h⟩).1 pre
  else 0

theorem sr2hrd_cls_nonneg (p : ℕ) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    0 ≤ sr2hrdCls M E sub p φ :=
  sr2lattCls_nonneg _ (sr2lattW_nonneg _ _ _) p φ

theorem sr2hrd_out_nonneg (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : 0 ≤ sr2hrdOut M E sub srk φ := by
  unfold sr2hrdOut; split_ifs <;> positivity

theorem sr2hrd_tail_nonneg (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : 0 ≤ sr2hrdTail M E sub srk φ := by
  unfold sr2hrdTail; split_ifs <;> norm_num

theorem sr2hrd_child_nonneg (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : 0 ≤ sr2hrdChild M E sub srk φ := by
  unfold sr2hrdChild; split_ifs <;> norm_num

theorem sr2hrdT_nonneg (i : Fin (sr2hrdT M E sub srk).length) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    0 ≤ ((sr2hrdT M E sub srk).get i).1 φ := by
  obtain ⟨i, hi⟩ := i
  have hi' : i < 6 := hi
  interval_cases i
  · exact sr2hrd_cls_nonneg M E sub 0 φ
  · exact sr2hrd_cls_nonneg M E sub 1 φ
  · exact sr2ltpiT_nonneg φ
  · exact sr2hrd_out_nonneg M E sub srk φ
  · exact sr2hrd_tail_nonneg M E sub srk φ
  · exact sr2hrd_child_nonneg M E sub srk φ

end Tests

/-! ## 3. The data -/

/-- **The concrete root data.** -/
noncomputable def sr2hrdD : Sr2hrmData where
  ty := sr2hrtTy
  dXb := sr2hrtDXb
  dZb := sr2hrtDZb
  Dn := 1
  hDn := Nat.one_pos
  T := fun M E _ sub srk => sr2hrdT M E sub srk
  hT := fun M E _ sub srk i φ => sr2hrdT_nonneg M E sub srk i φ
  U := fun M E _ sub srk => sr2hrdU M E sub srk
  hJT := sr2hrt_nJ_le




/-! ## 4. Root means -/

def Sr2hrdThrMeans : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ), Sr2hrmPool E sub →
      sr2hrdMean (sr2ltpiT (lay := sr2hrdLay M E.x.n)) ≤ 1 / 9 ∧
      sr2hrdMean (sr2hrdTail M E sub srk) ≤ 1 / 9 ∧ sr2hrdMean (sr2hrdChild M E sub srk) ≤ 1 / 9

def Sr2hrdOutTh : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ), Sr2hrmPool E sub →
      sr2hrdMean (sr2hrdOut M E sub srk) ≤ sr2hrdTh3 M E nSub

theorem sr2hrd_mean_le_th {lay : Sr2lakLay} (f : Sr2lakDig lay → ℚ) :
    sr2hrdMean f ≤ sr2hrdTh f := by
  unfold sr2hrdTh
  split_ifs with h
  · rw [h]; norm_num
  · exact le_rfl

theorem sr2hrd_th_pos {lay : Sr2lakLay} {f : Sr2lakDig lay → ℚ} (hf : ∀ φ, 0 ≤ f φ) :
    0 < sr2hrdTh f := by
  have h0 := sr2hrd_mean_nonneg hf
  unfold sr2hrdTh
  split_ifs with hz
  · norm_num
  · exact lt_of_le_of_ne h0 (Ne.symm hz)

/-- **The root estimator obligations from the threshold means and test 3's mean.** -/
theorem sr2hrd_means_of (h : Sr2hrdThrMeans) (hO : Sr2hrdOutTh) : Sr2hrRootMeans sr2hrdD := by
  intro M hM
  obtain ⟨N1, hN⟩ := h M hM
  obtain ⟨N2, hN2⟩ := hO M hM
  refine ⟨max N1 N2, fun N0 kThreshNum planNeed E hN1 hN0 hOk nSub sub srk hP => ?_⟩
  obtain ⟨hPI, hTl, hCh⟩ := hN N0 kThreshNum planNeed E (le_trans (le_max_left _ _) hN1) hN0
    hOk nSub sub srk hP
  have hOut := hN2 N0 kThreshNum planNeed E (le_trans (le_max_right _ _) hN1) hN0 hOk nSub sub srk hP
  refine sr2hrm_est_of_mean sr2hrdD (fun i pre => ?_) (fun i => ?_) (fun i => ?_)
  · show sr2hrdU M E sub srk i.val pre = _
    unfold sr2hrdU
    exact dif_pos (show i.val < (sr2hrdT M E sub srk).length from i.isLt)
  · obtain ⟨i, hi⟩ := i
    have hi' : i < 6 := hi
    interval_cases i
    · exact sr2hrd_th_pos (sr2hrd_cls_nonneg M E sub 0)
    · exact sr2hrd_th_pos (sr2hrd_cls_nonneg M E sub 1)
    · show (0 : ℚ) < 1 / 9; norm_num
    · exact sr2hrd_th3_pos M E nSub
    · show (0 : ℚ) < 1 / 9; norm_num
    · show (0 : ℚ) < 1 / 9; norm_num
  · rw [sr2hrm_meanQ_nil]
    obtain ⟨i, hi⟩ := i
    have hi' : i < 6 := hi
    interval_cases i
    · exact sr2hrd_mean_le_th (sr2hrdCls M E sub 0)
    · exact sr2hrd_mean_le_th (sr2hrdCls M E sub 1)
    · exact hPI
    · exact hOut
    · exact hTl
    · exact hCh

/-! ## 5. Test bounds at the selected digits -/

/-- The bound `T_i(φ) ≤ θ_i · (#T + 1/Dn)` of `sr2hrm_test_le`, at `sr2hrdD`. -/
def Sr2hrdTB (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : Prop :=
  ∀ i : Fin (sr2hrdT M E sub srk).length,
    ((((sr2hrdT M E sub srk).get i).1 φ : ℚ) : ℝ) ≤
      (((sr2hrdT M E sub srk).get i).2 : ℝ) * ((sr2hrdT M E sub srk).length + 1 / ((1 : ℕ) : ℝ))

section TB

variable {M : ℕ} {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {srk : Fin E.x.n → ℕ}
  {φ : Sr2lakDig (sr2hrdLay M E.x.n)}

theorem sr2hrd_tb_get (h : Sr2hrdTB M E sub srk φ) (i : ℕ) (hi : i < 6) :
    ((((sr2hrdT M E sub srk).get ⟨i, hi⟩).1 φ : ℚ) : ℝ) ≤
      (((sr2hrdT M E sub srk).get ⟨i, hi⟩).2 : ℝ) * 7 := by
  have := h ⟨i, hi⟩
  have h7 : ((sr2hrdT M E sub srk).length : ℝ) + 1 / ((1 : ℕ) : ℝ) = 7 := by
    rw [sr2hrdT_len]; norm_num
  rw [h7] at this
  exact this

theorem sr2hrd_cast_le {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ) * 7) : a ≤ 7 * b := by
  have : (a : ℝ) ≤ ((7 * b : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- **Class tests at the selected digits**: `T_p φ ≤ 7 · mean_p` (exact mean, no `+1`). -/
theorem sr2hrd_tb_cls (h : Sr2hrdTB M E sub srk φ) (p : ℕ) (hp : p < 2) :
    sr2hrdCls M E sub p φ ≤ 7 * sr2hrdMean (sr2hrdCls M E sub p) := by
  refine sr2hrd_le_mean_of_th (sr2hrd_cls_nonneg M E sub p) (by norm_num) ?_
  interval_cases p
  · have := sr2hrd_tb_get h 0 (by norm_num)
    have : ((sr2hrdCls M E sub 0 φ : ℚ) : ℝ) ≤
        ((sr2hrdTh (sr2hrdCls M E sub 0) : ℚ) : ℝ) * 7 := this
    exact sr2hrd_cast_le this
  · have := sr2hrd_tb_get h 1 (by norm_num)
    have : ((sr2hrdCls M E sub 1 φ : ℚ) : ℝ) ≤
        ((sr2hrdTh (sr2hrdCls M E sub 1) : ℚ) : ℝ) * 7 := this
    exact sr2hrd_cast_le this

/-- **Test 3 at the selected digits**: `nOut ≤ 7 · θ3`. -/
theorem sr2hrd_tb_out (h : Sr2hrdTB M E sub srk φ) :
    sr2hrdOut M E sub srk φ ≤ 7 * sr2hrdTh3 M E nSub := by
  have := sr2hrd_tb_get h 3 (by norm_num)
  have : ((sr2hrdOut M E sub srk φ : ℚ) : ℝ) ≤ ((sr2hrdTh3 M E nSub : ℚ) : ℝ) * 7 := this
  exact sr2hrd_cast_le this

theorem sr2hrd_tb_pi (h : Sr2hrdTB M E sub srk φ) : sr2ltpiT φ < 1 := by
  have := sr2hrd_tb_get h 2 (by norm_num)
  have : ((sr2ltpiT φ : ℚ) : ℝ) ≤ ((1 / 9 : ℚ) : ℝ) * 7 := this
  have : (sr2ltpiT φ : ℝ) < 1 := by push_cast at this; linarith
  exact_mod_cast this

theorem sr2hrd_tb_tail (h : Sr2hrdTB M E sub srk φ) : sr2hrdTail M E sub srk φ < 1 := by
  have := sr2hrd_tb_get h 4 (by norm_num)
  have : ((sr2hrdTail M E sub srk φ : ℚ) : ℝ) ≤ ((1 / 9 : ℚ) : ℝ) * 7 := this
  have : (sr2hrdTail M E sub srk φ : ℝ) < 1 := by push_cast at this; linarith
  exact_mod_cast this


/-- No bad tail tuple at the selected digits. -/
theorem sr2hrd_tb_tail_ok (h : Sr2hrdTB M E sub srk φ) (hn : 0 < E.x.n) (τ : ℕ)
    (hτ : τ < (sr2hrdDat M E sub srk hn φ).lab.nT) :
    ¬ sr2hrdTailBad E sub ((sr2hrdDat M E sub srk hn φ).frame sub) (sr2hrdDat M E sub srk hn φ).lab τ := by
  intro hb
  have h1 := sr2hrd_tb_tail h
  unfold sr2hrdTail at h1
  rw [dif_pos hn, if_pos ⟨τ, hτ, hb⟩] at h1
  exact lt_irrefl _ h1


/-- **Labels at the selected digits**: the P-injectivity test forces the rank bound, hence the
labelling of the affine datum on the reindexed names is exact (`sr2lal_labOK_dat` on the full
instance, `hdec` automatic there), and it pulls back to the hub names (`sr2hre_labOK_of`) since
`j ↦ (sub j, srk j)` is injective (`hdec`, `hrk`). -/
theorem sr2hrd_hlab (h : Sr2hrdTB M E sub srk φ) (hR : Sr2lakroRecC (sr2hrtTy0 M) M)
    (hn : 0 < E.x.n)
    (hdec : ∀ j₁ j₂ : Fin E.x.n, sub j₁ = sub j₂ → srk j₁ = srk j₂ → j₁ = j₂)
    (hrk : ∀ j, srk j < sr2hpySL E.x.n) :
    Sr2lvtLabOK (rootInstOfListInst E.x E.w) sub ((sr2hrdDat M E sub srk hn φ).frame sub)
        (sr2hrdDat M E sub srk hn φ).lab ∧
      Sr2lvtRpOK (rootInstOfListInst E.x E.w) sub ((sr2hrdDat M E sub srk hn φ).frame sub)
        (sr2hrdDat M E sub srk hn φ).lab := by
  have hok := sr2hrt_layOK hR E.x.n
  have hinj := sr2hre_E_inj (sr2hpySL_pos E.x.n) sub srk hdec hrk
  exact sr2hre_labOK_of _ _ (rootInstOfListInst E.x E.w) _ sub sr2hreP
    (sr2hre_P_E (sr2hpySL_pos E.x.n) sub srk) (sr2hre_inv_E (sr2hpySL_pos E.x.n) sub srk _ hinj)
    (sr2lal_labOK_dat φ sr2hreP (sr2hreFull E.x.n E.x.n _ E.w) ⟨0, hn⟩ _ hok
      (fun _ => sr2lag_rankB_lt hok φ (sr2late_pinj φ (sr2hrd_tb_pi h)) _ _) sr2hre_dec')

/-- **Point validity at any digits** (the RAM's `Sel.OK.hpts`): the affine lemma on the
reindexed names, pulled back along the injective `j ↦ (srk j % S)·nSub + sub j`. -/
theorem sr2hrd_ptsOK (hR : Sr2lakroRecC (sr2hrtTy0 M) M) (hn : 0 < E.x.n)
    (hdec : ∀ j₁ j₂ : Fin E.x.n, sub j₁ = sub j₂ → srk j₁ = srk j₂ → j₁ = j₂)
    (hrk : ∀ j, srk j < sr2hpySL E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) :
    Sr2lakPtsOK (rootInstOfListInst E.x E.w) sub (sr2hrdDat M E sub srk hn φ).ent
      (sr2hrdDat M E sub srk hn φ).t (sr2hrdDat M E sub srk hn φ).loc
      (sr2hrdDat M E sub srk hn φ).pts := by
  have hok := sr2hrt_layOK hR E.x.n
  have hinj := sr2hre_E_inj (sr2hpySL_pos E.x.n) sub srk hdec hrk
  exact sr2hre_ptsOK_of _ (rootInstOfListInst E.x E.w) _ sub sr2hreP
    (sr2hre_P_E (sr2hpySL_pos E.x.n) sub srk) hinj
    (sr2lag_ptsOK hok φ (sr2hreFull E.x.n E.x.n _ E.w) sr2hreP sr2hre_dec')

end TB

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the bridge at the concrete root data (`ModSr2HubRootBridge`)

Prefix `sr2hrb`.
Context of every statement (`Sr2hrbCtx`): `M ≥ 10^12`, an environment
with `Sr2PlanEnv.Ok`, a selection `S` with `S.OK orig`, the geometry hypotheses
`(S.geo orig S.Fr.ξ).Ok4 p`, and the test bounds `Sr2hrdTB` at `S.φ` (every root test is at most
`8 θ_i`).

**Proved here:**
* `sr2hrb_par`: the first two `DebCert` clauses with `xs pc = x(pc) = e/log₂N`: non-tail pieces
  use the root base and the first stop `≥ x` (`OK.rparN/rparF`); tail pieces have
  `79/250 < x ≤ 1` (`x ≤ 1` from the tail indicator test 5).

* `Sr2hrbBinScale`: `BinScale M k` of the plan. Inputs: `OK.ent` (entry clause, `sr2hpl_ent`),
  `OK.hBd` (`k ≥ 2`), the env's `2^w ≤ 16·qWinLo`, the frame's `nMid ≤ AB^t·ABU^t`
  (`Sr2lcFrameOK.nMid`), and tests 3/4: `nOut ≤ 8(mean + 1)` and
  `max_b size(b) ≤ 8(mean + 1)` (`sr2hrd_tb_out/bin`; `G.qList/donors/totalL` agree with
  `sr2hrdBinSize`). Math content: the means of tests 3 and 4,
  `8(mean + 1) ≤ (log₂n+1)^k n^{B*+10⁻⁹}` resp. `n^{bill−B*+10⁻⁹}`.
* `Sr2hrbMom`: the moment clause of `DebCert` with `cls pc = S.rc (S.rk pc)` (`sr2hrbPc` casts a
  plan piece index to a selection piece index). Inputs: the class
  tests `T_p(φ) ≤ 8(mean_p + 1)` (`sr2hrd_tb_cls`), the phase clause `OK.phase` with
  `sr2hpz_mean_le`, the child parameters `sr2hpc_par_*`, chunk sizes. Math content: the root
  analogue of `sr2latl_link` (padded piece proxies of class `p` `≤ κ_p · T_p`, with the
  per-tuple instance masses `|L|·|E|` bounded per candidate) and the class mean bound
  (`sr2late_cls_mean_le` + `Sr2lateSecOK` at the root layout).
* `Sr2hrbLoc`: the local-steps clause of `DebCert` (piece count, `locSteps`, tail probes).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

def Sr2hrbCtx (M : ℕ) (E : Sr2PlanEnv) {nPools : ℕ} (p : ℕ → Fin nPools)
    (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools) : Prop :=
  S.OK orig ∧ (S.geo orig S.Fr.ξ).Ok4 p ∧ Sr2hrdTB M E S.sub S.srk S.φ



def Sr2hrbBinScale : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools) (Ad : Sr2hpAddr E (S.geo orig S.Fr.ξ)),
      Sr2hrbCtx M E p S orig → (sr2hpLayout p (S.geo orig S.Fr.ξ) Ad).BinScale M k



/-! ## The parameter clauses -/

section Par

variable {M : ℕ} {E : Sr2PlanEnv} (S : Sr2hpySel E sr2hrdD.rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools)










end Par

/-! ## The bridge -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: phase means of the piece counts (`ModSr2HubPlanPhase`)

For the math half (`Sr2hpMath`): the phase tests of `Sel` (`Sr2hpySel.test`) have means bounded
by phase-independent candidate counts.

* `sr2hpz_iw_eq`: the unmerged reduced count `Iw` of a transposed extracted child, as a sum over
  (row, column, slab, donor key, receiver key) of the reduced congruence with the shift `δ`;
* `sr2hpz_iw_sum`: if every active row's shift is `ξ a − ξ b` with `a ≠ b` (distinct phase
  classes), then `Σ_ξ Iw(ξ) = (2^w)^n / 2^{w'} · cand`, `cand` the number of candidates
  (`sr2hpzCand`);
* `sr2hpz_iwM_le`, `sr2hpz_sol_le`: `IwM ≤ Iw` and `sols ≤ Iw`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `SrSol` as a product. -/
def sr2hpzSolEquiv (numR numI numJ w : ℕ) :
    SrSol numR numI numJ w ≃ Fin numR × Fin numI × ZMod (2 ^ w) × Fin numJ × ZMod (2 ^ w) where
  toFun s := (s.v, s.i, s.d, s.j, s.l)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv s := rfl
  right_inv x := rfl



section Iw

variable {numR numI numJ w w' R_rect I_slab J_rect : ℕ} (inst : SrListInst numR numI numJ w)
  (vRMap : Fin R_rect → Fin numR) (iMap : Fin I_slab → Fin numI)
  (hi : Function.Injective iMap) (jMap : Fin J_rect → Fin numJ)
  (vDMap : Fin R_rect → Fin J_rect → Fin numR) (pred : Fin R_rect → Fin J_rect → Bool)
  (cap : ℕ)
  (hcap : ∀ r' : Fin R_rect, (∑ j' : Fin J_rect,
    if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0) ≤ cap)
  (mask : Fin J_rect → Fin I_slab → Bool) (hw : w' ≤ w)





end Iw

/-! ## The pieces of a selection -/

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)


theorem sr2hpz_extξ (ξ : Fin S.Fr.F.nCls → ZMod (2 ^ E.w)) (c : Fin S.Fr.F.nCls) :
    S.extξ ξ c.val = ξ c := by
  simp [extξ]

/-- The selected frame has one phase class per point. -/
theorem sr2hpz_cls_inj {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig) :
    Function.Injective S.Fr.F.cls := by
  rw [hS.frame]
  exact sr2lakCls_inj _ _






end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: threshold means of the root tests (`ModSr2HubRootThr`)

Prefix `sr2hrh`. Proves the P-injectivity part of `Sr2hrdThrMeans`: at every root layout
(`M ≥ 10^12`) the mean of `sr2ltpiT` is at most `(17^{dZ} − 1)/17^{RHO} ≤ 1/9`, since per block
`dZb + 1 ≤ rho` (`⌊bw z⌋ + 5 ≤ ⌊bw ρ⌋` as `bw (ρ − z) ≥ 6`).

`sr2hrh_thr_of : Sr2hrhIndMeans → Sr2hrdThrMeans`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2hrh_bw_ge {M : ℕ} (hM : 10 ^ 98 ≤ M) : 10 ^ 11 ≤ sr2hrtBw M := by
  have := sr2hrt_bw_add M; omega

/-- `⌊bw z⌋ + 5 ≤ ⌊bw ρ⌋` at the root. -/
theorem sr2hrh_floor_gap {M : ℕ} (hM : 10 ^ 98 ≤ M) :
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z + 5 ≤
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho := by
  unfold sr2lakrW
  have hb : (10 ^ 11 : ℚ) ≤ (sr2hrtBw M : ℚ) := by exact_mod_cast sr2hrh_bw_ge hM
  have hz : srCert2Primary.aff.z = 4582833848477009139 / 40000000000000000000 := rfl
  have hr : srCert2Primary.aff.rho = 290466440515159 / 2500000000000000 := rfl
  rw [hz, hr]
  apply Nat.le_floor
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) (sr2hrtBw M))
    (by norm_num : (0 : ℚ) ≤ 4582833848477009139 / 40000000000000000000))
  push_cast
  nlinarith

/-- **Per block** `dZb + 1 ≤ rho`. -/
theorem sr2hrh_dZ_succ_le {M : ℕ} (hM : 10 ^ 98 ≤ M) : sr2hrtDZb M + 1 ≤ (sr2hrtTy M).rho := by
  show Nat.log 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) + 1 ≤
    Nat.clog 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho)
  set a := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z
  set b := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho
  have hab : a + 5 ≤ b := sr2hrh_floor_gap hM
  have h1 : Nat.log 17 (2 ^ a) + 1 = Nat.log 17 (2 ^ a * 17) := by
    rw [Nat.log_mul_base (by norm_num) (by positivity)]
  have h2 : 2 ^ a * 17 ≤ 2 ^ b :=
    calc 2 ^ a * 17 ≤ 2 ^ a * 2 ^ 5 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (a + 5) := by rw [pow_add]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  rw [h1]
  exact (Nat.log_mono_right h2).trans (Nat.log_le_clog _ _)

/-- **Mean of the P-injectivity test** at the root layout. -/
theorem sr2hrh_pi_mean {M : ℕ} (hM : 10 ^ 98 ≤ M) (n : ℕ) :
    sr2hrdMean (sr2ltpiT (lay := sr2hrdLay M n)) ≤ 1 / 9 := by
  have h := sr2ltpi_T_mean_le (lay := sr2hrdLay M n)
  rw [sr2hrd_mean_cast] at h
  set dZ := (sr2hrdLay M n).dZ
  set RHO := (sr2hrdLay M n).RHO
  have hle : dZ + 1 ≤ RHO := by
    have hnB := sr2hpl_nB_pos (M := M) (by omega) n
    have e1 : dZ = sr2hplNB M n * sr2hrtDZb M := rfl
    have e2 : RHO = sr2hplNB M n * (sr2hrtTy M).rho := by
      show (sr2hrdLay M n).tot (·.rho) = _
      exact sr2hpl_tot _ _ _ _ _ _
    rw [e1, e2]
    have := Nat.mul_le_mul_left (sr2hplNB M n) (sr2hrh_dZ_succ_le hM)
    rw [Nat.mul_add, mul_one] at this
    omega
  have hpow : (17 : ℝ) ^ (dZ + 1) ≤ (17 : ℝ) ^ RHO := pow_le_pow_right₀ (by norm_num) hle
  have hpos : (0 : ℝ) < (17 : ℝ) ^ RHO := by positivity
  have hsub : ((17 ^ dZ - 1 : ℕ) : ℝ) ≤ (17 : ℝ) ^ dZ := by
    have : 17 ^ dZ - 1 ≤ 17 ^ dZ := Nat.sub_le _ _
    exact_mod_cast this
  have key : ((17 ^ dZ - 1 : ℕ) : ℝ) / (17 : ℝ) ^ RHO ≤ 1 / 9 := by
    rw [div_le_iff₀ hpos]
    rw [pow_succ] at hpow
    linarith
  have : ((sr2hrdMean (sr2ltpiT (lay := sr2hrdLay M n)) : ℚ) : ℝ) ≤ ((1 / 9 : ℚ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

def Sr2hrhIndMeans : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ), Sr2hrmPool E sub →
      sr2hrdMean (sr2hrdTail M E sub srk) ≤ 1 / 9 ∧ sr2hrdMean (sr2hrdChild M E sub srk) ≤ 1 / 9

theorem sr2hrh_thr_of (h : Sr2hrhIndMeans) : Sr2hrdThrMeans := by
  intro M hM
  obtain ⟨N1, hN⟩ := h M hM
  exact ⟨N1, fun N0 kThreshNum planNeed E hN1 hN0 hOk nSub sub srk hP =>
    ⟨sr2hrh_pi_mean hM E.x.n, hN N0 kThreshNum planNeed E hN1 hN0 hOk nSub sub srk hP⟩⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
sr2hb_plan_done                       (this file, proved glue)
    ├ Sr2hrRootMeans D  mean of every root test ≤ its allowance (math, §3/§5 moments)
    ├ Sr2hrmLab D       label validity `S.LabOK` at the selected digits (formerly Sel.OK.hlab)
    ├ Sr2hrmBridge D    test bounds at the selected digits + Sel.OK + G.Ok → BinScale ∧ DebCert
    └ Sr2hpRam D.rg     RAM half: the planner writes `sr2hpLayout p G Ad` with
                        `p = orig ∘ sub` and `G.Sel rg M`, placed, record Oks, memory
```

`rg : Sr2hpRootGeo` is the root geometry map (a node-free affine family datum
`Sr2lakFD n n w nSub` per `M, E, sub`, ModSr2LayAffineKindFam), the root analogue of
`Sr2lakGeoMap`.
`Sel` (frame
from the family at digits with `pe ≤ peB`, rectangles = the labelling's tuples as a pair-level
exact cover, batching, child parameters, phases within `3×` their means) is in
ModSr2HubPlanSel.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-- Output of `sr2hpS_plan`: the fields of `Sr2HubPlanOut`, with the planner writing the plan
`sr2hpLayout p G Ad` of a geometry `G` with `G.Ok4 p`. -/
structure Sr2hpPlanOut (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ)
    (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need) (N0c : ℕ)
    (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (needC : List ℕ → Need) where
  N0 : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  oBin : ℕ
  oPiece : ℕ
  iIP : ℕ
  ic : ℕ
  planNeed : List ℕ → Need
  CP : ℕ
  kP : ℕ
  eP : ℚ
  kS : ℕ
  hN0 : 16 ≤ N0
  hkThresh_lo : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  heP : 0 ≤ eP ∧ (eP : ℝ) ≤ srCeilExp2
  hBinsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iBins]? = some (srRootPrimaryBinsBody (oBin + binEntry))
  hDebitsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iDebits]? = some (srRootAllDebitsLoopFixedBody (oPiece + pieceEntry))
  hBinAt : sr2hbAt P_plan oBin (binCode oBin iIP)
  hPieceAt : sr2hbAt P_plan oPiece (pieceCode oPiece ic)
  hIP : SolvesN incProdTask P_plan iIP T_IP need_IP
  hChild : SrChildSolves2 (fun _ => True) N0c P_plan ic stepsC needC
  hPlan : ∀ (Rext : Program) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → d ≤ E.dp →
      Meets E.lim (P_plan ++ Rext) iPlan (d + 1)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ (sr2plBudget CP kP eP E.x.n)
        (fun rB μ1 => ∃ (G : Sr2hpGeo E nPools) (Ad : Sr2hpAddr E G),
          Ad.POOL_IN = POOL_IN ∧ rB = (G.nOuter : ℤ) ∧ G.Ok4 p ∧
          (sr2hpLayout p G Ad).Placed ∧
          (sr2hpLayout p G Ad).BinScale M kS ∧ (sr2hpLayout p G Ad).DebCert kS ∧
          (∀ b, ((sr2hpLayout p G Ad).bins b).Ok need_IP d) ∧
          (∀ pc, ((sr2hpLayout p G Ad).pieces pc).Ok N0c needC d) ∧
          (∀ a, a < sr2hbTallyLo E → Ad.img a = μ a) ∧
          Sr2PlanMem E nPools (sr2hbAux E Ad.AUX_END Ad.img) μ 0 0 μ1)

/-- Output of the RAM half: the fields of `Sr2hpPlanOut` without `kS`, the planner writing
`sr2hpLayout p G Ad` of a selected geometry (`G.Sel rg M`, pools refined by sub-pools). -/
structure Sr2hpRamOut (rg : Sr2hpRootGeo) (binCode pieceCode : ℕ → ℕ → List Stmt)
    (binEntry pieceEntry M : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need) (N0c : ℕ)
    (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (needC : List ℕ → Need) where
  N0 : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  oBin : ℕ
  oPiece : ℕ
  iIP : ℕ
  ic : ℕ
  planNeed : List ℕ → Need
  CP : ℕ
  kP : ℕ
  eP : ℚ
  hN0 : 16 ≤ N0
  hkThresh_lo : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  heP : 0 ≤ eP ∧ (eP : ℝ) ≤ srCeilExp2
  hBinsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iBins]? = some (srRootPrimaryBinsBody (oBin + binEntry))
  hDebitsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iDebits]? = some (srRootAllDebitsLoopFixedBody (oPiece + pieceEntry))
  hBinAt : sr2hbAt P_plan oBin (binCode oBin iIP)
  hPieceAt : sr2hbAt P_plan oPiece (pieceCode oPiece ic)
  hIP : SolvesN incProdTask P_plan iIP T_IP need_IP
  hChild : SrChildSolves2 (fun _ => True) N0c P_plan ic stepsC needC
  hPlan : ∀ (Rext : Program) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → d ≤ E.dp →
      Meets E.lim (P_plan ++ Rext) iPlan (d + 1)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ (sr2plBudget CP kP eP E.x.n)
        (fun rB μ1 => ∃ (G : Sr2hpGeo E nPools) (Ad : Sr2hpAddr E G),
          Ad.POOL_IN = POOL_IN ∧ rB = (G.nOuter : ℤ) ∧
          (∀ j : Fin E.x.n, p j.val = G.orig (G.sub j)) ∧ G.Sel rg M ∧
          (sr2hpLayout p G Ad).Placed ∧
          (∀ b, ((sr2hpLayout p G Ad).bins b).Ok need_IP d) ∧
          (∀ pc, ((sr2hpLayout p G Ad).pieces pc).Ok N0c needC d) ∧
          (∀ a, a < sr2hbTallyLo E → Ad.img a = μ a) ∧
          Sr2PlanMem E nPools (sr2hbAux E Ad.AUX_END Ad.img) μ 0 0 μ1)






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the record conditions of the root type (`ModSr2HubRootRecC`)

Prefix `sr2hrc`.

The root type has widths at `bw = M − ⌊M/10^93⌋` (F1) and the template `sr2hplA` at `M`. Its axes
satisfy exactly `r − d = O_t + v_t`, `d = O_s − ρ − v_t`, `m = O_s + x_f + v_y`
(`sr2hrc_rates`), so the template capacities are `⌊M·rate⌋`, while every width is at most
`bw·rate` (floors, `sr2hrc_list_le`). The spare `(M − bw)·rate ≥ 100·rate` (`M ≥ 10^12`) absorbs the
floors and the `+1`s; `sr2lakrc_num` then gives the sparse conditions.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Numbers -/

/-- The axes of the root template. -/
theorem sr2hrc_axes : sr2hplA.r = 2931033554384841 / 2500000000000000 ∧
    sr2hplA.m = 1103879641593493 / 2500000000000000 ∧ sr2hplA.d = 267168287715381 / 1000000000000000 := by
  have h := sr2hr_calls_fields
  rw [(Classical.choose_spec sr2hr_calls).1] at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
  exact ⟨h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩

/-- Mass of the root's omitted section. -/
theorem sr2hrc_mass : (srCert2Primary.aff.O.sites.map fun s => s.2).sum =
    1894999997 / 25000000000 := by
  decide +kernel

/-- Source rate of the root's omitted section. -/
theorem sr2hrc_src : (srCert2Primary.aff.O.sites.map fun s =>
    s.2 * ((srMaskBits 17 s.1).length : ℚ)).sum = 1931749219607223 / 5000000000000000 := by
  decide +kernel

theorem sr2hrc_fr : (0 : ℚ) ≤ srFreeRate 17 ∧ srFreeRate 17 ≤ 1 ∧
    (1 : ℚ) / 10 ≤ 17 * (1894999997 / 25000000000) * srFreeRate 17 -
      290466440515159 / 2500000000000000 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2. Floors over a site list -/

theorem sr2hrc_W_le (bw : ℕ) {q : ℚ} (hq : 0 ≤ q) : ((sr2lakrW bw q : ℕ) : ℚ) ≤ bw * q :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hq)

theorem sr2hrc_W_gt (bw : ℕ) (q : ℚ) : (bw : ℚ) * q < ((sr2lakrW bw q : ℕ) : ℚ) + 1 :=
  Nat.lt_floor_add_one _

/-- `Σ_s ⌊bw m_s⌋ f_s ≤ bw Σ_s m_s f_s` for `m_s, f_s ≥ 0`. -/
theorem sr2hrc_list_le (bw : ℕ) (sites : List (ℕ × ℚ)) (f : ℕ → ℚ)
    (h0 : ∀ s ∈ sites, 0 ≤ s.2) (hf : ∀ s ∈ sites, 0 ≤ f s.1) :
    (sites.map fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ) * f s.1).sum ≤
      bw * (sites.map fun s => s.2 * f s.1).sum := by
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := h0 s (List.mem_cons_self ..)
    have hfs := hf s (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h0 x (List.mem_cons_of_mem _ hx))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have := mul_le_mul_of_nonneg_right (sr2hrc_W_le bw hs) hfs
    nlinarith

/-- Slot count of a mask section, as a rational sum. -/
theorem sr2hrc_len_eq (bw : ℕ) (sites : List (ℕ × ℚ)) :
    ((sr2lakrMasks bw sites).length : ℚ) =
      (sites.map fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ) * 1).sum := by
  rw [sr2lakry_masks_len]
  push_cast
  simp only [mul_one, List.map_map]
  rfl

/-- Source bits of a mask section, as a rational sum. -/
theorem sr2hrc_pop_eq (bw : ℕ) (sites : List (ℕ × ℚ)) :
    ((sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) =
      (sites.map fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ) * ((srMaskBits 17 s.1).length : ℚ)).sum := by
  rw [sr2lakry_masks_pop]
  push_cast
  simp only [List.map_map, sr2lakry_pop_eq]
  congr 1
  exact List.map_congr_left fun s _ => by simp

theorem sr2hrc_bits_le (r : ℕ) : (srMaskBits 17 r).length ≤ 17 := by
  rw [← sr2lakry_pop_eq]; exact sr2lakry_pop_le r

theorem sr2hrc_sum_sub (sites : List (ℕ × ℚ)) (g : ℕ × ℚ → ℚ) (p : ℕ → ℚ) :
    (sites.map fun s => g s * (17 - p s.1)).sum =
      17 * (sites.map fun s => g s * 1).sum - (sites.map fun s => g s * p s.1).sum := by
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- Target bits of a mask section: `17·|masks| − pop ≤ bw (17 mass − source)`. -/
theorem sr2hrc_tgt_le (bw : ℕ) (sites : List (ℕ × ℚ)) (h0 : ∀ s ∈ sites, 0 ≤ s.2) :
    ((17 * (sr2lakrMasks bw sites).length - sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) ≤
      bw * (17 * (sites.map fun s => s.2).sum -
        (sites.map fun s => s.2 * ((srMaskBits 17 s.1).length : ℚ)).sum) := by
  rw [Nat.cast_sub (sr2lakry_pop_list_le _), Nat.cast_mul, sr2hrc_pop_eq, sr2hrc_len_eq]
  have h := sr2hrc_list_le bw sites (fun r => 17 - ((srMaskBits 17 r).length : ℚ)) h0
    (fun s _ => by have := sr2hrc_bits_le s.1; simp only [sub_nonneg]; exact_mod_cast this)
  have e2 := sr2hrc_sum_sub sites (fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ)) (fun r => ((srMaskBits 17 r).length : ℚ))
  have e3 := sr2hrc_sum_sub sites (fun s => s.2) (fun r => ((srMaskBits 17 r).length : ℚ))
  simp only [mul_one] at e2 e3 ⊢
  rw [e2, e3] at h
  exact h

/-! ## 3. The record conditions -/

set_option exponentiation.threshold 512 in
theorem sr2hrc_pow_big : ∀ q : ℕ, 1 ≤ q → 4 * 10 ^ 96 * (q + 1) + 32 ≤ 2 ^ (330 * q) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : 1 ≤ 2 ^ (330 * q) := Nat.one_le_two_pow
    have e : 2 ^ (330 * (q + 1)) = 2 ^ (330 * q) * 2 ^ 330 := by rw [← pow_add]; ring_nf
    rw [e]
    have : 2 ^ (330 * q) * 2 ^ 330 = 2 ^ (330 * q) + 2 ^ (330 * q) * (2 ^ 330 - 1) := by
      rw [Nat.mul_sub, mul_one]; have : 2 ^ (330 * q) ≤ 2 ^ (330 * q) * 2 ^ 330 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    rw [this]
    have h2 : 4 * 10 ^ 96 ≤ 2 ^ (330 * q) * (2 ^ 330 - 1) :=
      le_trans (by norm_num) (Nat.mul_le_mul_right _ h1)
    nlinarith

theorem sr2hrc_exp_big {g E M : ℕ} (hg : 1000 ≤ g) (hM : M < 10 ^ 93 * (g + 1))
    (hE : 43 * (g / 100) ≤ E) : 2 * (16 + 2 * M) ≤ 2 ^ E := by
  obtain ⟨q, hq⟩ : ∃ q, q = g / 1000 := ⟨_, rfl⟩
  have hgq : g < 1000 * (q + 1) := by omega
  have hq1 : 1 ≤ q := by omega
  have h1 := sr2hrc_pow_big q hq1
  have h2 : 2 ^ (330 * q) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
  omega

/-- **`Sr2hrtRecC`**: the root type passes the sparse record conditions for `M ≥ 10^12`. -/
theorem sr2hrtRecC_done : Sr2hrtRecC := by
  intro M hM
  obtain ⟨hr, hm, hd⟩ := sr2hrc_axes
  obtain ⟨hf0, hf1, hfρ⟩ := sr2hrc_fr
  refine ⟨fun h => absurd h (show ¬ (false = true) from Bool.false_ne_true), fun _ => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = M / 10 ^ 93 := ⟨_, rfl⟩
  have hg9 : 1000 ≤ g := by omega
  have hMg : M < 10 ^ 93 * (g + 1) := by omega
  have hgM : g ≤ M := by omega
  obtain ⟨bw, hbw⟩ : ∃ bw, bw = sr2hrtBw M := ⟨_, rfl⟩
  have hbwq : (bw : ℚ) = M - g := by
    rw [hbw, sr2hrtBw, sr2hplBw, ← hg, Nat.cast_sub hgM]
  have hg9q : (1000 : ℚ) ≤ g := by exact_mod_cast hg9
  have hbw0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  -- the root's rates
  have evt : srCert2Primary.aff.vt = 149749 / 50000000 := rfl
  have evy : srCert2Primary.aff.vy = 58882172111723 / 10000000000000000 := rfl
  have exf : srCert2Primary.aff.xf = 493137955047803 / 10000000000000000 := rfl
  have erho : srCert2Primary.aff.rho = 290466440515159 / 2500000000000000 := rfl
  -- widths
  have hsites : ∀ s ∈ srCert2Primary.aff.O.sites, (0 : ℚ) ≤ s.2 := by
    intro s hs; simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h <;> rw [h] <;> norm_num
  have qnO : ((sr2lakrMasks bw srCert2Primary.aff.O.sites).length : ℚ) ≤
      bw * (1894999997 / 25000000000) := by
    have := sr2hrt_masks_len_le bw _ hsites
    rw [← sr2hrc_mass]; exact this
  have qpop : ((sr2lakrPop (sr2lakrMasks bw srCert2Primary.aff.O.sites) : ℕ) : ℚ) ≤
      bw * (1931749219607223 / 5000000000000000) := by
    rw [sr2hrc_pop_eq, ← sr2hrc_src]
    exact sr2hrc_list_le bw srCert2Primary.aff.O.sites (fun r => ((srMaskBits 17 r).length : ℚ))
      hsites fun _ _ => Nat.cast_nonneg _
  have qoT := sr2hrc_tgt_le bw _ hsites
  rw [sr2hrc_mass, sr2hrc_src] at qoT
  have qvt : ((sr2lakrW bw srCert2Primary.aff.vt : ℕ) : ℚ) ≤ bw * (149749 / 50000000) :=
    (sr2hrc_W_le bw (by rw [evt]; norm_num)).trans_eq (by rw [evt])
  have qvy : ((sr2lakrW bw srCert2Primary.aff.vy : ℕ) : ℚ) ≤ bw * (58882172111723 / 10000000000000000) :=
    (sr2hrc_W_le bw (by rw [evy]; norm_num)).trans_eq (by rw [evy])
  have qxf : ((sr2lakrW bw srCert2Primary.aff.xf : ℕ) : ℚ) ≤ bw * (493137955047803 / 10000000000000000) :=
    (sr2hrc_W_le bw (by rw [exf]; norm_num)).trans_eq (by rw [exf])
  have qrho : (bw : ℚ) * (290466440515159 / 2500000000000000) <
      ((sr2lakrW bw srCert2Primary.aff.rho : ℕ) : ℚ) + 1 :=
    lt_of_eq_of_lt (by rw [erho]) (sr2hrc_W_gt bw _)
  -- template exponents
  set eA := ⌊(M : ℚ) * (sr2hplA.r - sr2hplA.d)⌋₊ with heA
  set eB := ⌊(M : ℚ) * sr2hplA.d⌋₊ with heB
  set eU := ⌊(M : ℚ) * sr2hplA.m⌋₊ with heU
  have fA := Nat.lt_floor_add_one ((M : ℚ) * (sr2hplA.r - sr2hplA.d))
  have fB := Nat.lt_floor_add_one ((M : ℚ) * sr2hplA.d)
  rw [← heA] at fA; rw [← heB] at fB
  rw [hr, hd] at fA heA; rw [hd] at fB heB; rw [hm] at heU
  have fA' : (eA : ℚ) ≤ M * (2931033554384841 / 2500000000000000 - 267168287715381 / 1000000000000000) := by
    rw [heA]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by norm_num))
  subst hbw
  set τ := sr2hrtTy0 M with hτ
  have hA : sr2lakrrA τ M = 2 ^ eA := by
    show (incDimsPow (ShareDims.ofAxes sr2hplA M) 1).ACU = _
    simp [incDimsPow, ShareDims.ofAxes, heA, hr, hd]
  have hB : sr2lakrrB τ M = 2 ^ eB := by
    show (incDimsPow (ShareDims.ofAxes sr2hplA M) 1).CU = _
    simp [incDimsPow, ShareDims.ofAxes, heB, hd]
  have hU : sr2lakrrAbu τ M = 2 ^ eU := by
    show (incDimsPow (ShareDims.ofAxes sr2hplA M) 1).ABU = _
    simp [incDimsPow, ShareDims.ofAxes, heU, hm]
  obtain ⟨Kb, hKb⟩ : ∃ Kb, Kb = sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites) +
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.vy + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf := ⟨_, rfl⟩
  have qKb : (Kb : ℚ) ≤ (sr2hrtBw M : ℚ) * (1103879641593493 / 2500000000000000) := by
    rw [hKb]; push_cast; linarith
  have hKe : Kb + 43 * (g / 100) ≤ eU := by
    rw [heU]
    apply Nat.le_floor
    have h4 : ((g / 100 : ℕ) : ℚ) ≤ g / 100 := Nat.cast_div_le
    push_cast
    rw [hbwq] at qKb
    linarith
  refine sr2lakrc_num τ M eA eB eU Kb hA hB hU ?_ ?_ ?_ (by omega) ?_
  · -- oT + tp ≤ eA
    show 17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length -
      sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites) +
        sr2lakrW (sr2hrtBw M) srCert2Primary.aff.vt ≤ eA
    rw [heA]
    apply Nat.le_floor
    rw [Nat.cast_add]
    rw [hbwq] at qoT qvt
    have : (0 : ℚ) ≤ g := Nat.cast_nonneg _
    linarith
  · -- names
    refine sr2lakry_norb_le τ [srCert2Primary.powers.1, srCert2Primary.powers.2] rfl
      (fun m hm => sr2hrt_mask_lt M m (List.mem_append_right _ hm)) ?_ ?_ ?_
    · intro u hu; simp [srCert2Primary] at hu; rcases hu with h | h <;> rw [h] <;> norm_num
    · show 2 * 2 ^ (17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length) ≤
        17 ^ Nat.clog 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho) * 2 ^ (eA + eB)
      have hr17 : 2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho ≤
          17 ^ Nat.clog 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho) :=
        Nat.le_pow_clog (by norm_num) _
      have hex : 17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length + 1 ≤
          sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho + (eA + eB) := by
        have : ((17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length + 1 : ℕ) : ℚ) <
            ((sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho + (eA + eB) : ℕ) : ℚ) + 1 := by
          push_cast
          rw [hbwq] at qnO qrho
          linarith
        exact Nat.lt_add_one_iff.1 (by exact_mod_cast this)
      calc 2 * 2 ^ (17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length)
          = 2 ^ (17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length + 1) := by ring
        _ ≤ 2 ^ (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho + (eA + eB)) :=
            Nat.pow_le_pow_right two_pos hex
        _ = 2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.rho * 2 ^ (eA + eB) := pow_add _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hr17
    · refine sr2lakrc_phi _ _ _ _ ?_
      have hnO1 := mul_le_mul_of_nonneg_right qnO (sub_nonneg.2 hf1)
      have hfb := mul_le_mul_of_nonneg_left hfρ hbw0
      have : (4 : ℚ) + 17 * ((sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length : ℚ) *
          (1 - srFreeRate 17) ≤ ((eA + eB : ℕ) : ℚ) := by
        push_cast
        rw [hbwq] at hnO1 hfb
        nlinarith
      exact_mod_cast this
  · -- nKey ≤ 2^Kb
    show 2 ^ sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites) *
      2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.vy *
      17 ^ Nat.log 17 (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf) ≤ 2 ^ Kb
    rw [hKb, pow_add, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 17 (by positivity))
  · -- the W12 overhead
    have hKA : Kb + eA ≤ 2 * M := by
      have : ((Kb + eA : ℕ) : ℚ) ≤ 2 * M := by
        push_cast; rw [hbwq] at qKb; nlinarith
      exact_mod_cast this
    calc 2 * max 16 (Kb + eA) ≤ 2 * (16 + 2 * M) := by
          have := max_le (show 16 ≤ 16 + 2 * M by omega) (show Kb + eA ≤ 16 + 2 * M by omega)
          omega
      _ ≤ 2 ^ (eU - Kb) := sr2hrc_exp_big hg9 hMg (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the tail indicator vanishes for large `n` (`ModSr2HubRootTail`)

Prefix `sr2hrl`. Test 5 (`sr2hrdTail`: some tuple with nonempty rows is tail with `x > 1 + 10⁻⁷`) is
**identically zero** once `log₂ n ≥ 10^10·M`:

* the crossing count of every tuple is at most the target positions `FT + OT` of the root layout
  (`sr2hrl_sig_le`), i.e. `nB·(fT + oT)` with `nTy = 1`;
* per block `fT + oT ≤ bw·c₀`, `c₀ as in sr2hrl_rate` (the target rate of `srCert2Primary.aff`,
  `sr2hrl_T_le`);
* `bw·nB ≤ log₂ n + bw` (F1: `bw`-bit blocks) and `log₂ N = ⌊log₂ n·199401/200000⌋`, so
  `e ≤ (1 + 10⁻⁷)·log₂ N` (`sr2hrl_e_le`), i.e. `x ≤ 1 + 10⁻⁷` for every tuple (the target rate
  is slightly larger than `c`, so `x ≤ 1` is false in general).

Hence the mean of test 5 is `0` for `n ≥ 2^{10^10 M}` (`sr2hrl_tail_mean`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. Target positions per block -/

theorem sr2hrl_bits_le (m : ℕ) : (srMaskBits 17 m).length ≤ 17 := by
  unfold srMaskBits
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2hrl_list_sub (l : List (ℕ × ℚ)) (g : ℕ × ℚ → ℚ) (h : ℕ × ℚ → ℚ) :
    (l.map fun s => g s * 1).sum * 17 - (l.map fun s => g s * h s).sum =
      (l.map fun s => g s * (17 - h s)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

/-- Target positions of a mask section: `17·#slots − #source bits ≤ bw · Σ m_s (17 − |s|)`. -/
theorem sr2hrl_sec_le (bw : ℕ) (sites : List (ℕ × ℚ)) (h0 : ∀ s ∈ sites, 0 ≤ s.2) :
    (((17 * (sr2lakrMasks bw sites).length - sr2lakrPop (sr2lakrMasks bw sites) : ℕ)) : ℚ) ≤
      bw * (sites.map fun s => s.2 * (17 - ((srMaskBits 17 s.1).length : ℚ))).sum := by
  have hlen := sr2hrc_len_eq bw sites
  have hpop := sr2hrc_pop_eq bw sites
  have hle : ((sr2lakrPop (sr2lakrMasks bw sites) : ℕ) : ℚ) ≤
      17 * ((sr2lakrMasks bw sites).length : ℚ) := by
    rw [hlen, hpop]
    have : ∀ l : List (ℕ × ℚ),
        (l.map fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ) * ((srMaskBits 17 s.1).length : ℚ)).sum ≤
          17 * (l.map fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ) * 1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        have hb : ((srMaskBits 17 a.1).length : ℚ) ≤ 17 := by exact_mod_cast sr2hrl_bits_le a.1
        have hw : (0 : ℚ) ≤ ((sr2lakrW bw a.2 : ℕ) : ℚ) := Nat.cast_nonneg _
        nlinarith
    exact this sites
  have hle' : sr2lakrPop (sr2lakrMasks bw sites) ≤ 17 * (sr2lakrMasks bw sites).length := by
    exact_mod_cast hle
  rw [Nat.cast_sub hle']
  push_cast
  rw [hlen, hpop, mul_comm (17 : ℚ), sr2hrl_list_sub sites (fun s => ((sr2lakrW bw s.2 : ℕ) : ℚ))
    (fun s => ((srMaskBits 17 s.1).length : ℚ))]
  exact sr2hrc_list_le bw sites (fun m => 17 - ((srMaskBits 17 m).length : ℚ)) h0
    (fun s _ => by have := sr2hrl_bits_le s.1; simp only [sub_nonneg]; exact_mod_cast this)

/-- The target rate of the root record. -/
theorem sr2hrl_rate :
    (srCert2Primary.aff.F.sites.map fun s => s.2 * (17 - ((srMaskBits 17 s.1).length : ℚ))).sum +
      (srCert2Primary.aff.O.sites.map fun s =>
        s.2 * (17 - ((srMaskBits 17 s.1).length : ℚ))).sum = 124625627249 / 125000000000 := by
  decide +kernel

theorem sr2hrl_F_nonneg : ∀ s ∈ srCert2Primary.aff.F.sites, 0 ≤ s.2 := by
  intro s hs; simp [srCert2Primary] at hs; rcases hs with h | h | h | h | h | h <;> rw [h] <;>
    norm_num

theorem sr2hrl_O_nonneg : ∀ s ∈ srCert2Primary.aff.O.sites, 0 ≤ s.2 := by
  intro s hs; simp [srCert2Primary] at hs; rcases hs with h | h | h | h | h <;> rw [h] <;>
    norm_num

/-- **Per block** `fT + oT ≤ bw·c₀`. -/
theorem sr2hrl_T_le (M : ℕ) :
    (((sr2hrtTy M).fT + (sr2hrtTy M).oT : ℕ) : ℚ) ≤
      sr2hrtBw M * (124625627249 / 125000000000) := by
  have hF := sr2hrl_sec_le (sr2hrtBw M) srCert2Primary.aff.F.sites sr2hrl_F_nonneg
  have hO := sr2hrl_sec_le (sr2hrtBw M) srCert2Primary.aff.O.sites sr2hrl_O_nonneg
  have e1 : (sr2hrtTy M).fT = 17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.F.sites).length -
      sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.F.sites) := rfl
  have e2 : (sr2hrtTy M).oT = 17 * (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites).length -
      sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.O.sites) := rfl
  rw [Nat.cast_add, e1, e2, ← sr2hrl_rate, mul_add]
  exact add_le_add hF hO

/-! ## 2. Crossing counts -/

/-- The crossing count of a base tuple is at most the target positions of the layout. -/
theorem sr2hrl_sigG_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) (g : ℕ) :
    sr2lagSigG φ τ g ≤ lay.FT + lay.OT := by
  unfold sr2lagSigG
  refine add_le_add ((List.length_filter_le _ _).trans ?_) ((List.length_filter_le _ _).trans ?_)
  · unfold sr2lagCrF; exact (List.length_filter_le _ _).trans (by simp)
  · unfold sr2lagCrO; exact (List.length_filter_le _ _).trans (by simp)

/-- **Crossing count of a root tuple** `≤ nB·(fT + oT)`. -/
theorem sr2hrl_sig_le (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (hn : 0 < E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (τ : ℕ) :
    ((sr2hrdDat M E sub srk hn φ).lab.sig τ).sum ≤
      sr2hplNB M E.x.n * ((sr2hrtTy M).fT + (sr2hrtTy M).oT) := by
  show ((List.range 1).map (sr2lagSigG φ (sr2lagTbAt φ τ))).sum ≤ _
  simp only [List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine (sr2hrl_sigG_le φ _ 0).trans (le_of_eq ?_)
  show (sr2hrdLay M E.x.n).tot (·.fT) + (sr2hrdLay M E.x.n).tot (·.oT) = _
  rw [sr2hpl_tot, sr2hpl_tot, Nat.mul_add]

/-! ## 3. `x ≤ 1` for large `n` -/

theorem sr2hrl_log2N (n : ℕ) : Nat.log2 (sr2hpcN n) = Nat.log2 n * 199401 / 200000 := by
  unfold sr2hpcN; exact Nat.log2_two_pow

/-- **`e ≤ (1 + 10⁻⁷)·log₂ N`** for every tuple once `log₂ n ≥ 10^10 M` (F1: `bw·nB ≤ log₂ n + bw`,
and the target rate `c₀` exceeds `c = 199401/200000`). -/
theorem sr2hrl_e_le {M : ℕ} (hM : 10 ^ 98 ≤ M) {n e : ℕ} (hL : 10 ^ 10 * M ≤ Nat.log2 n)
    (he : e ≤ sr2hplNB M n * ((sr2hrtTy M).fT + (sr2hrtTy M).oT)) :
    10 ^ 7 * e ≤ (10 ^ 7 + 1) * (Nat.log2 n * 199401 / 200000) := by
  set L := Nat.log2 n
  set k := L * 199401 / 200000
  set nB := sr2hplNB M n
  set T := (sr2hrtTy M).fT + (sr2hrtTy M).oT
  have hT : (T : ℚ) ≤ sr2hrtBw M * (124625627249 / 125000000000) := sr2hrl_T_le M
  have hnB : sr2hrtBw M * nB ≤ L + M := sr2hpl_nB_bw_le (by omega) n
  have hk : 199401 * L ≤ 200000 * k + 199999 := by
    have := Nat.div_add_mod (L * 199401) 200000; have := Nat.mod_lt (L * 199401) (by norm_num : 200000 > 0)
    omega
  have hk' : (199401 : ℚ) * L ≤ 200000 * k + 199999 := by exact_mod_cast hk
  have heq : (e : ℚ) ≤ nB * T := by exact_mod_cast he
  have hnBq : (sr2hrtBw M : ℚ) * nB ≤ L + M := by exact_mod_cast hnB
  have hLq : (10 ^ 10 : ℚ) * M ≤ L := by exact_mod_cast hL
  have hMq : (10 ^ 12 : ℚ) ≤ M := by exact_mod_cast (le_trans (by norm_num : (10:ℕ) ^ 12 ≤ 10 ^ 98) hM)
  have hnB0 : (0 : ℚ) ≤ nB := Nat.cast_nonneg _
  -- e ≤ c₀·(L + M)
  have h1 : (e : ℚ) ≤ (124625627249 / 125000000000) * (L + M) := by
    calc (e : ℚ) ≤ nB * T := heq
      _ ≤ nB * (sr2hrtBw M * (124625627249 / 125000000000)) := mul_le_mul_of_nonneg_left hT hnB0
      _ = (sr2hrtBw M * nB) * (124625627249 / 125000000000) := by ring
      _ ≤ (L + M) * (124625627249 / 125000000000) := mul_le_mul_of_nonneg_right hnBq (by norm_num)
      _ = _ := by ring
  have h2 : (10 ^ 7 : ℚ) * e ≤ (10 ^ 7 + 1) * k := by nlinarith
  exact_mod_cast h2

/-- **`x ≤ 1 + 10⁻⁷`** for every root tuple once `log₂ n ≥ 10^10 M`. -/
theorem sr2hrl_x_le {M : ℕ} (hM : 10 ^ 98 ≤ M) (E : Sr2PlanEnv) {nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hn : 0 < E.x.n) (hL : 10 ^ 10 * M ≤ Nat.log2 E.x.n)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (τ : ℕ) :
    srExchRate (sr2hpcN E.x.n) ((sr2hrdDat M E sub srk hn φ).lab.sig τ).sum ≤ 1 + 1 / 10 ^ 7 := by
  have he := sr2hrl_e_le hM hL (sr2hrl_sig_le M E sub srk hn φ τ)
  unfold srExchRate
  rw [sr2hrl_log2N]
  set k := Nat.log2 E.x.n * 199401 / 200000
  have hk : (10 ^ 7 : ℚ) * (((sr2hrdDat M E sub srk hn φ).lab.sig τ).sum : ℚ) ≤
      (10 ^ 7 + 1) * max (1 : ℚ) (k : ℚ) := by
    have h' : ((10 ^ 7 * ((sr2hrdDat M E sub srk hn φ).lab.sig τ).sum : ℕ) : ℚ) ≤
        (((10 ^ 7 + 1) * max 1 k : ℕ) : ℚ) := by
      exact_mod_cast he.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
    push_cast at h'
    norm_num at h' ⊢
    linarith
  have hpos : (0 : ℚ) < max (1 : ℚ) (k : ℚ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **Test 5 vanishes** for `log₂ n ≥ 10^10 M`. -/
theorem sr2hrl_tail_zero {M : ℕ} (hM : 10 ^ 98 ≤ M) (E : Sr2PlanEnv) {nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hL : 10 ^ 10 * M ≤ Nat.log2 E.x.n)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : sr2hrdTail M E sub srk φ = 0 := by
  unfold sr2hrdTail
  split_ifs with hn h
  · exfalso
    obtain ⟨τ, -, -, -, hx⟩ := h
    exact absurd (sr2hrl_x_le hM E sub srk hn hL φ τ) (not_le.2 hx)
  · rfl
  · rfl

/-- **Mean of test 5** is `0` for `n ≥ 2^{10^10 M}`. -/
theorem sr2hrl_tail_mean {M : ℕ} (hM : 10 ^ 98 ≤ M) (E : Sr2PlanEnv) {nSub : ℕ}
    (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hn : 2 ^ (10 ^ 10 * M) ≤ E.x.n) :
    sr2hrdMean (sr2hrdTail M E sub srk) ≤ 1 / 9 := by
  have hL : 10 ^ 10 * M ≤ Nat.log2 E.x.n :=
    (Nat.le_log2 (by have := Nat.one_le_two_pow (n := 10 ^ 10 * M); omega)).2 hn
  unfold sr2hrdMean
  simp only [sr2hrl_tail_zero hM E sub srk hL, sum_const_zero, zero_div]
  norm_num

/-! ## 4. The indicator means from the child half -/

def Sr2hrlChildMeans : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ), Sr2hrmPool E sub →
      sr2hrdMean (sr2hrdChild M E sub srk) ≤ 1 / 9

/-- **`Sr2hrhIndMeans` from the child half** (the tail half is `sr2hrl_tail_mean`, with
`N1 ≥ 2^{10^10 M}`). -/
theorem sr2hrl_ind_of (h : Sr2hrlChildMeans) : Sr2hrhIndMeans := by
  intro M hM
  obtain ⟨N1, hN⟩ := h M hM
  refine ⟨max N1 (2 ^ (10 ^ 10 * M)), fun N0 kThreshNum planNeed E hN1 hN0 hOk nSub sub srk hP => ?_⟩
  refine ⟨sr2hrl_tail_mean hM E sub srk ?_, hN N0 kThreshNum planNeed E
    (le_trans (le_max_left _ _) hN1) hN0 hOk nSub sub srk hP⟩
  exact le_trans (le_max_right _ _) (le_trans hN1 hOk.hN0)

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
# Planner hub: the child indicator vanishes (`ModSr2HubRootChild`)

Prefix `sr2hrj`. Test 6 (`sr2hrdChild`: some non-tail tuple with nonempty rows breaks a child
size bound) is **identically zero** for sub-pools within the size bound `Sr2hrmPool`:

* clause 1 (names): a piece's slab is a slab **half** (`i % 2 = h`, `sr2hpcSlabH`), so it has at
  most `⌈n/2⌉ ≤ 2^{⌊log₂ n⌋}` reads, and `4·N^{1+J} = 4·2^{⌊⌊12463L/200000⌋·200000/199401⌋} ≥ 2^L`
  (`sr2hrj_half_le`);
* clause 2 (row donor mass): `|L v j| ≤ 1`, so the mass of a row is at most the size of the donor's
  sub-pool, `≤ 4·N^{1−ν}` by `Sr2hrmPool`;
* clause 3 (row receiver count): `|E v i| ≤ 1`, so it is at most the slab half's length.

Hence `Sr2hrlChildMeans` holds with `N1 = 0` (`sr2hrj_childMeans`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. Arithmetic: `⌈n/2⌉ ≤ 4·N^{1+J}` -/

theorem sr2hrj_J_num : (1 + srJ2).num.toNat = 200000 := by decide +kernel

theorem sr2hrj_J_den : (1 + srJ2).den = 199401 := by decide +kernel

/-- **`⌈n/2⌉ ≤ 4·N^{1+J}`** for every `n`. -/
theorem sr2hrj_half_le (n : ℕ) : (n + 1) / 2 ≤ 4 * srExpSizeExact (sr2hpcN n) (1 + srJ2) := by
  unfold srExpSizeExact srDyadicExpExact
  rw [sr2hrj_J_num, sr2hrj_J_den, sr2hrl_log2N]
  set L := Nat.log2 n
  set e := Nat.log2 n * 199401 / 200000 * 200000 / 199401
  have hLe : L ≤ e + 2 := by
    have h1 := Nat.div_add_mod (L * 199401) 200000
    have h2 := Nat.mod_lt (L * 199401) (by norm_num : 200000 > 0)
    have h3 := Nat.div_add_mod (L * 199401 / 200000 * 200000) 199401
    have h4 := Nat.mod_lt (L * 199401 / 200000 * 200000) (by norm_num : 199401 > 0)
    omega
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have h2 : (n + 1) / 2 ≤ 2 ^ L := by
    rw [pow_succ] at hn
    omega
  calc (n + 1) / 2 ≤ 2 ^ L := h2
    _ ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by norm_num) hLe
    _ = 4 * 2 ^ e := by rw [pow_add]; ring

/-! ## 2. Lists of reads and names -/

/-- A duplicate-free list of `Fin n` of one parity has at most `⌈n/2⌉` entries. -/
theorem sr2hrj_par_len {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) (h : ℕ) :
    (l.filter fun i => decide (i.val % 2 = h)).length ≤ (n + 1) / 2 := by
  have hnd : (l.filter fun i => decide (i.val % 2 = h)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have : (l.filter fun i => decide (i.val % 2 = h)).toFinset.card ≤
      (Finset.range ((n + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val / 2)
    · intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := i.isLt
      omega
    · intro i₁ h₁ i₂ h₂ he
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at h₁ h₂
      simp only at he
      apply Fin.ext
      omega
  simpa using this

theorem sr2hrj_E_card (E : Sr2PlanEnv) (v i : Fin E.x.n) :
    ((rootInstOfListInst E.x E.w).E v i).card ≤ 1 := by
  simp only [rootInstOfListInst, SrListInst.ofRoot]
  split_ifs <;> simp

theorem sr2hrj_L_card (E : Sr2PlanEnv) (v j : Fin E.x.n) :
    ((rootInstOfListInst E.x E.w).L v j).card ≤ 1 := by
  simp only [rootInstOfListInst, SrListInst.ofRoot]
  split_ifs <;> simp

theorem sr2hrj_sum_le_len {α : Type*} (l : List α) (f : α → ℕ) (hf : ∀ a, f a ≤ 1) :
    (l.map f).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have := hf a; omega

section Child

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
  (F : Sr2lcFrame E.x.n E.x.n nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2hrj_slab_nodup (τ : ℕ) : (sr2hrdSlab E sub F lab τ).Nodup :=
  (List.nodup_finRange _).filter _

theorem sr2hrj_cols_nodup (τ : ℕ) : (sr2hrdCols E sub F lab τ).Nodup :=
  (List.nodup_finRange _).filter _

/-- Clause 1: a slab half has at most `4·N^{1+J}` reads. -/
theorem sr2hrj_slabH_le (τ h : ℕ) :
    (sr2hrdSlabH E sub F lab τ h).length ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 + srJ2) :=
  (sr2hrj_par_len (sr2hrj_slab_nodup E sub F lab τ) h).trans (sr2hrj_half_le _)

/-- Clause 3: receiver `E` count of a row over a slab half. -/
theorem sr2hrj_rowE_le (τ h : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2hrdRowE E sub F lab τ h x ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 + srJ2) :=
  (sr2hrj_sum_le_len _ _ (fun i => sr2hrj_E_card E x.1.1 i)).trans (sr2hrj_slabH_le E sub F lab τ h)

/-- Clause 2: the donor mass of a row is at most its donor's sub-pool size. -/
theorem sr2hrj_mass_le (hP : Sr2hrmPool E sub) (τ : ℕ)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2hrdRowMass E sub F lab τ x ≤ 4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2) := by
  unfold sr2hrdRowMass
  rw [← List.sum_toFinset _ (sr2hrj_cols_nodup E sub F lab τ)]
  refine le_trans ?_ (hP x.2.2)
  calc ∑ j ∈ (sr2hrdCols E sub F lab τ).toFinset,
        (if sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0)
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin E.x.n)), (if sub j = x.2.2 then 1 else 0) := by
        refine (Finset.sum_le_sum fun j _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _)
        split_ifs
        · exact sr2hrj_L_card E _ _
        · exact le_rfl
    _ = (Finset.univ.filter fun j : Fin E.x.n => sub j = x.2.2).card := by
        rw [Finset.card_filter]

/-- **Every tuple meets the child size bounds.** -/
theorem sr2hrj_childOK (hP : Sr2hrmPool E sub) (τ : ℕ) : sr2hrdChildOK E sub F lab τ :=
  ⟨fun h _ => sr2hrj_slabH_le E sub F lab τ h,
    fun x _ => sr2hrj_mass_le E sub F lab hP τ x,
    fun h _ x _ => sr2hrj_rowE_le E sub F lab τ h x⟩

end Child

/-- **Test 6 vanishes** for sub-pools within the size bound. -/
theorem sr2hrj_child_zero (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ)
    (hP : Sr2hrmPool E sub) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) : sr2hrdChild M E sub srk φ = 0 := by
  unfold sr2hrdChild
  split_ifs with hn h
  · exfalso
    obtain ⟨τ, -, -, -, hbad⟩ := h
    exact hbad (sr2hrj_childOK E sub _ _ hP τ)
  · rfl
  · rfl

/-- **`Sr2hrlChildMeans`** (with `N1 = 0`). -/
theorem sr2hrj_childMeans : Sr2hrlChildMeans := by
  intro M _
  refine ⟨0, fun N0 kThreshNum planNeed E _ _ _ nSub sub srk hP => ?_⟩
  unfold sr2hrdMean
  simp only [sr2hrj_child_zero M E sub srk hP, sum_const_zero, zero_div]
  norm_num

/-- **`Sr2hrhIndMeans`** (tail and child halves both proved). -/
theorem sr2hrj_indMeans : Sr2hrhIndMeans := sr2hrl_ind_of sr2hrj_childMeans

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Approved statement changes in the staging copies (Canon/Sel4/Stubs4/RootMath; the frozen
Sel/Stubs/Assembly are untouched and do not import Canon or Sel4):
* Math-half statements are `∃ N1, ∀ N0 ≥ N1`.
* Child `capB` is `pcCapB` (ModSr2HubDefs/ModSr2HubPlanDef).
* **Slab halves (fix (c), third pass).** A piece key `(τ, b, cr, c)` has column chunk `c / 2` and
  slab half `c % 2`. The piece's slab is `sr2hpcSlabH τ (c % 2)` (reads with `i % 2 = c % 2`), so it
  has `≤ ⌈n/2⌉ ≤ 4·N^{1+J}` reads. Before this, a whole tuple slab could be all `n` reads
  (dense RQ/EY), and `4·N^{1+J} = 2^{⌊log₂ n⌋} < n` when `599·⌊log₂ n⌋ mod 200000 ∈ [1, 598]`
  (e.g. `log₂ n = 10473`). `Sel4.OK.pslab` is now `⊆ ∧ length ≤ (n+1)/2`, and batEx/batInj
  take a slab read.
* **Sub-pool sizes (third pass).** New clause `Sel4.OK.hpool`: each sub-pool has
  `≤ 4·N^{1−ν}` names (`Sr2hrmPool`, ModSr2HubRootMath). It is threaded through
  `Sr2hrRootMeans`, `Sr2hrdThrMeans`, `Sr2hrhIndMeans` and `Sr2hrlChildMeans`. Without it,
  `sub ≡ 0` with dense EX gives row mass `n > 4·N^{1−ν}`. The RAM half meets it with
  `sub j = j % nSub`.

Proved: `sr2hrp_layOK`, `sr2hrp_lab`, the PI mean, the tail half (`sr2hrl_tail_mean`), **the child
half** (`sr2hrj_childMeans`: test 6 is identically 0, since slab halves, `|E|, |L| ≤ 1` and
`Sr2hrmPool` make every child size bound deterministic), and so `sr2hrj_indMeans`.

Remaining, in order:
1. `Sr2hrnOutMean`, `Sr2hrnBinMean` (math: the means of tests 3/4 at the root layout; unverified,
   and test 4 is a max over bins, so its mean needs a union/second-moment bound).
2. `Sr2hrbMom` (use `sr2hrk_mask_facts` and `sr2lbq_hBq0/1` with `Y := sr2lbqYty`; route in the
   Bridge doc).
3. `Sr2hrbLoc` (piece count now at most doubles because of slab halves).
4. `Sr2hpRam sr2hrdD.rg` (separate task). It must now establish `OK.hpool`. Its child
   preconditions numJ/capA/capB are deterministic: `pslab`, `hpool`, `sr2hrj_E_card/L_card`.

Pitfalls: `(sr2hpLayout p (S.geo orig S.Fr.ξ) Ad).nPieces` vs `S.nPieces` unification times out
(whnf of `S.keys`); go through `sr2hrbPc` (a `Fin.cast`) and `sr2hrb_eqT/N/F/E` (`delta` then
`rfl`, raised heartbeats). For per-bin facts use `show` with `(S.geo orig S.Fr.ξ).qList b` etc.
and `sr2hrn_size_le` at `{ S.Fr with ξ := S.Fr.ξ }`.

Prefix `sr2hrp`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **Label validity at the root data** (`Sr2hrmLab sr2hrdD`): the P-injectivity test bound
forces the rank bound; `hsubdec` of `Sel.OK` is the decoding hypothesis. -/
theorem sr2hrp_lab : Sr2hrmLab sr2hrdD := by
  intro M hM E S nPools orig hS hT
  exact (sr2hrd_hlab (M := M) (E := E) (sub := S.sub) (srk := S.srk) (φ := S.φ) hT
    (sr2hrtRecC_done M hM) S.hn hS.hsubdec hS.hrk).1




/-- Every root layout is admissible (`sr2hrtRecC_done`, ModSr2HubRootRecC). -/
theorem sr2hrp_layOK {M : ℕ} (hM : 10 ^ 98 ≤ M) (n : ℕ) :
    Sr2lagLayOK (sr2hrdLay M n) M :=
  sr2hrt_layOK (sr2hrtRecC_done M hM) n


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
# Planner hub: the pointwise bin-size bound, part 1 (`ModSr2HubRootBinM`)

Prefix `sr2hrnm`. Toward `Sr2hrnBinPt` (ModSr2HubRootBin): the size of an outer bin
(`sr2hrdBinSize`) is bounded by the number `P_b` of points `(v, s)` in the bin:

`size_b ≤ n·P_b + nRow + nMid + 2·C·P_b`, with `C` the largest sub-pool (`Sr2hrmPool`), since
* every read is determined by `(readBlk, readI)` (`hridx`), so a bin has `≤ n·P_b` queries;
* `|L v j| ≤ 1` (`sr2hrj_L_card`), so `totalL` and `#donors` are at most the number of pairs
  `(v, j)` whose point `(v, sub j)` is in the bin, `≤ C·P_b`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section BinM

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
  (F : Sr2lcFrame E.x.n E.x.n nSub)

/-- Points of outer bin `b`. -/
def sr2hrnmPb (b : ℕ) : ℕ :=
  ((univ : Finset (Fin E.x.n × Fin nSub)).filter fun P => sr2hrdOuter E F P = b).card

/-- Reads are determined by their block and index (`hridx`). -/
theorem sr2hrnm_reads_inj {N0 kThreshNum : ℕ} {planNeed : List ℕ → Need}
    (hOk : Sr2PlanEnv.Ok N0 kThreshNum planNeed E) :
    Function.Injective fun r : Fin E.R => (E.readBlk r, E.readI r) := by
  intro r₁ r₂ h
  simp only [Prod.mk.injEq] at h
  have h1 := hOk.hridx r₁
  have h2 := hOk.hridx r₂
  rw [h.1, h.2] at h1
  rw [h1] at h2
  exact Fin.ext (by exact_mod_cast h2)

/-- **Queries of a bin**: at most `n·P_b`. -/
theorem sr2hrnm_q_le (hinj : Function.Injective fun r : Fin E.R => (E.readBlk r, E.readI r))
    (b : ℕ) :
    ((univ : Finset (Fin E.R × Fin nSub)).filter fun q =>
        sr2hrdOuter E F (E.readBlk q.1, q.2) = b).card ≤ sr2hrnmPb E F b * E.x.n := by
  unfold sr2hrnmPb
  refine le_trans (Finset.card_le_card_of_injOn (t := ((univ : Finset (Fin E.x.n × Fin nSub)).filter
    fun P => sr2hrdOuter E F P = b) ×ˢ (univ : Finset (Fin E.x.n)))
    (fun q => ((E.readBlk q.1, q.2), E.readI q.1)) ?_ ?_) ?_
  rotate_left 2
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Set.mem_setOf_eq,
      Finset.mem_univ, true_and, Finset.coe_univ, Set.mem_univ, and_true]
    exact hq
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    have hr : q₁.1 = q₂.1 := hinj (Prod.ext h.1.1 h.2)
    exact Prod.ext hr h.1.2

/-- Pairs `(v, j)` whose point is in bin `b`: at most `C·P_b`. -/
theorem sr2hrnm_pairs_le {C : ℕ}
    (hC : ∀ s : Fin nSub, ((univ : Finset (Fin E.x.n)).filter fun j => sub j = s).card ≤ C)
    (b : ℕ) :
    ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
        sr2hrdOuter E F (c.1, sub c.2) = b).card ≤ C * sr2hrnmPb E F b := by
  set S := (univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
    sr2hrdOuter E F (c.1, sub c.2) = b
  have himg : S.image (fun c => (c.1, sub c.2)) ⊆
      (univ : Finset (Fin E.x.n × Fin nSub)).filter fun P => sr2hrdOuter E F P = b := by
    intro P hP
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hP
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc
  refine (Finset.card_le_mul_card_image (f := fun c : Fin E.x.n × Fin E.x.n => (c.1, sub c.2))
    S C ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card himg))
  intro P _
  refine le_trans ?_ (hC P.2)
  refine Finset.card_le_card_of_injOn (fun c => c.2) ?_ ?_
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    rw [← hc.2]
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc₁ hc₂
    have e1 := hc₁.2; have e2 := hc₂.2
    rw [← e2] at e1
    exact Prod.ext (Prod.mk.inj e1).1 h

/-- **`totalL` of a bin** is at most the pairs in the bin. -/
theorem sr2hrnm_L_le (b : ℕ) :
    (∑ v : Fin E.x.n, ∑ j : Fin E.x.n,
        if sr2hrdOuter E F (v, sub j) = b then ((rootInstOfListInst E.x E.w).L v j).card else 0) ≤
      ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
        sr2hrdOuter E F (c.1, sub c.2) = b).card := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact sr2hrj_L_card E v j
  · exact le_rfl

/-- **Donors of a bin** are at most the pairs in the bin. -/
theorem sr2hrnm_don_le (b : ℕ) :
    ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
        ((rootInstOfListInst E.x E.w).L c.1 c.2).Nonempty ∧ sr2hrdOuter E F (c.1, sub c.2) = b).card ≤
      ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
        sr2hrdOuter E F (c.1, sub c.2) = b).card :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h => h.2)

/-- **Bin size from the points of the bin**: `size_b ≤ n·P_b + nRow + nMid + 2·C·P_b`. -/
theorem sr2hrnm_size_le {C : ℕ}
    (hinj : Function.Injective fun r : Fin E.R => (E.readBlk r, E.readI r))
    (hC : ∀ s : Fin nSub, ((univ : Finset (Fin E.x.n)).filter fun j => sub j = s).card ≤ C)
    (b : ℕ) :
    sr2hrdBinSize E sub F b ≤
      sr2hrnmPb E F b * E.x.n + F.nRow + F.nMid + 2 * (C * sr2hrnmPb E F b) := by
  unfold sr2hrdBinSize
  have h1 := sr2hrnm_q_le E F hinj b
  have h2 := (sr2hrnm_L_le E sub F b).trans (sr2hrnm_pairs_le E sub F hC b)
  have h3 := (sr2hrnm_don_le E sub F b).trans (sr2hrnm_pairs_le E sub F hC b)
  omega

end BinM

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
# Planner hub: the pointwise bin-size bound, part 2: points of an outer bin (`ModSr2HubRootBinP`)

Prefix `sr2hrnp`. At ANY digit vector `φ` of an affine layout, for a fixed row `v`, the pool
words `a` of one outer bin are determined by `(source label, omitted source bits, CX(U(v, a)))`
(`sr2hrnp_inj`): the outer bin fixes the unused sources, the overflow and the fixed
representative `CA(U(v, a))`; `U = F_{CX} CA` (`sr2lalr_F_CX`); the fixed word, given the label,
determines the physical fixed words (slot permutations are permutations, orientations are
bijective), hence the fixed source bits (`sr2lal_posFS`). So (`sr2hrnp_pb_le`)

`P_b ≤ numR · labS · 2^OS · 17^dX`.

At the hub root the frame's outer bin is the point datum's `outer` (`sr2hrnp_outer`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inj

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- **A pool word of an outer bin is determined by its label, omitted source bits and fixed
transporter** (row `v` fixed). -/
theorem sr2hrnp_inj {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR) (a₁ a₂ : Fin nP)
    (ho : (sr2lagPts lay φ π).outer (v, a₁) = (sr2lagPts lay φ π).outer (v, a₂))
    (hls : sr2lagLabS lay a₁.val = sr2lagLabS lay a₂.val)
    (hos : sr2lagBits lay.OS (sr2lagOSb lay a₁.val) = sr2lagBits lay.OS (sr2lagOSb lay a₂.val))
    (hx : sr2lagCX φ (sr2lagU φ v.val a₁.val) = sr2lagCX φ (sr2lagU φ v.val a₂.val)) :
    a₁ = a₂ := by
  have ho' := ho
  simp only [sr2lagPts, sr2lagNInvS] at ho'
  obtain ⟨hus, hov, hrk⟩ := sr2lalk_mix3_mod (sr2lalb_US_lt lay _)
    (sr2lalb_OvS_lt lay a₁.isLt) (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _))
    (sr2lalb_US_lt lay _) (sr2lalb_OvS_lt lay a₂.isLt)
    (sr2lalk_rank_lt _ _ (sr2lalk_CA_mem φ _)) ho'
  have hCA : sr2lagCA φ (sr2lagU φ v.val a₁.val) = sr2lagCA φ (sr2lagU φ v.val a₂.val) :=
    sr2lalk_rank_inj _ _ (fun x _ y _ e => sr2lagCodeS_inj _ e) (sr2lalk_CA_mem φ _)
      (sr2lalk_CA_mem φ _) hrk
  have hu : sr2lagU φ v.val a₁.val = sr2lagU φ v.val a₂.val := by
    rw [← sr2lalr_F_CX φ (sr2lagU φ v.val a₁.val), ← sr2lalr_F_CX φ (sr2lagU φ v.val a₂.val),
      hCA, hx]
  set ls₁ := sr2lagLabS lay a₁.val with hls₁
  set ls₂ := sr2lagLabS lay a₂.val with hls₂
  have hF : ∀ β < lay.nB, ∀ p < (lay.ty β).nF, ∀ i : ℕ, i < 17 →
      sr2lagPhysF lay v.val a₁.val β p (i : ZMod 17) =
        sr2lagPhysF lay v.val a₂.val β p (i : ZMod 17) := by
    intro β hβ p hp i _
    set q := sr2lagPermInv (lay.ty β).nF (sr2lagD φ (sr2lagFFix lay ls₁ β)) p with hq
    have hqlt : q < (lay.ty β).nF := sr2lalb_permInv_lt hp
    have hsl : sr2lagFSlot φ ls₁ β q = p := sr2lalb_perm_permInv hp
    have hslt : lay.off (·.nF) β + q < lay.mF := sr2lalr_off_lt lay (·.nF) hβ hqlt
    have h := congrFun hu ⟨_, hslt⟩
    simp only [sr2lagU, sr2lalr_fSite lay hβ hqlt] at h
    rw [← hls₁, ← hls₂, ← hls, hsl] at h
    have h2 := congrArg (fun w => w (srAff17Apply (sr2lagFOri φ ls₁ β q) (i : ZMod 17))) h
    simp only [srAff17ActWord_apply] at h2
    exact h2
  apply Fin.ext
  rw [← sr2lalb_asmS lay a₁.val, ← sr2lalb_asmS lay a₂.val, hus, hov, ← hls₁, ← hls₂, hls, hos]
  refine sr2lalb_asmS_congr lay (fun k hk => ?_) (fun _ _ => rfl)
  obtain ⟨⟨h1, h2, h3⟩, -, h5⟩ := sr2lal_posFS lay v.val a₁.val hk
  obtain ⟨-, -, h5'⟩ := sr2lal_posFS lay v.val a₂.val hk
  rw [← h5, ← h5']
  exact hF _ h1 _ h2 _ h3

/-- **Pool words of one outer bin at a fixed row**: at most `labS · 2^OS · 17^dX`. -/
theorem sr2hrnp_row_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v : Fin numR) (b : ℕ) :
    ((univ : Finset (Fin nP)).filter fun a => (sr2lagPts lay φ π).outer (v, a) = b).card ≤
      lay.labS * 2 ^ lay.OS * 17 ^ lay.dX := by
  have hT : ((range lay.labS ×ˢ range (2 ^ lay.OS)) ×ˢ
      (univ : Finset (Fin lay.dX → ZMod 17))).card = lay.labS * 2 ^ lay.OS * 17 ^ lay.dX := by
    rw [card_product, card_product, card_range, card_range, card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  rw [← hT]
  refine card_le_card_of_injOn (fun a => ((sr2lagLabS lay a.val,
    sr2lagBits lay.OS (sr2lagOSb lay a.val)), sr2lagCX φ (sr2lagU φ v.val a.val))) ?_ ?_
  · intro a _
    simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
    exact ⟨Nat.mod_lt _ (sr2lalb_labS_pos lay), sr2lalb_bits_lt _ _⟩
  · intro a₁ h₁ a₂ h₂ h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
    simp only [Prod.mk.injEq] at h
    exact sr2hrnp_inj φ π v a₁ a₂ (h₁.trans h₂.symm) h.1.1 h.1.2 h.2

/-- **Points of one outer bin**: `P_b ≤ numR · labS · 2^OS · 17^dX`. -/
theorem sr2hrnp_pts_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (b : ℕ) :
    ((univ : Finset (Fin numR × Fin nP)).filter fun P => (sr2lagPts lay φ π).outer P = b).card ≤
      numR * (lay.labS * 2 ^ lay.OS * 17 ^ lay.dX) := by
  set S := (univ : Finset (Fin numR × Fin nP)).filter fun P => (sr2lagPts lay φ π).outer P = b
  refine (card_le_mul_card_image (f := fun P : Fin numR × Fin nP => P.1) S
    (lay.labS * 2 ^ lay.OS * 17 ^ lay.dX) fun v _ => ?_).trans ?_
  · refine le_trans ?_ (sr2hrnp_row_le φ π v b)
    refine card_le_card_of_injOn (fun P => P.2) ?_ ?_
    · intro P hP
      simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hP ⊢
      rw [← hP.2]; exact hP.1
    · intro P₁ h₁ P₂ h₂ h
      simp only [S, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

end Inj

/-! ## The frame's outer bin is the point datum's -/

theorem sr2hrnp_outer (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc) {numR numJ nP : ℕ}
    (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP) (P : Fin numR × Fin nP) :
    ((sr2lakfFrame ent t loc D π).bin P).val /
        (sr2lakfFrame ent t loc D π).dims.ACU ^ (sr2lakfFrame ent t loc D π).t = D.outer P := by
  show sr2lnkfEnc (sr2lnkfA ent) t (D.outer P) (sr2lakfAcu loc D ent P) /
      (incMixDims ent.1 ent.2).ACU ^ t = D.outer P
  rw [← (sr2lnkf_prods ent).1]
  exact sr2lnkf_enc_div ((sr2lakfAddr ent t loc D π).acu_ok P)

/-- **Points of an outer bin of the root frame** at any digit vector. -/
theorem sr2hrnp_pb_le (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (srk : Fin E.x.n → ℕ) (hn : 0 < E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (b : ℕ) :
    sr2hrnmPb E ((sr2hrdDat M E sub srk hn φ).frame sub) b ≤
      E.x.n * ((sr2hrdLay M E.x.n).labS * 2 ^ (sr2hrdLay M E.x.n).OS *
        17 ^ (sr2hrdLay M E.x.n).dX) := by
  unfold sr2hrnmPb sr2hrdOuter
  have e : ∀ P, ((((sr2hrdDat M E sub srk hn φ).frame sub).bin P).val /
      ((sr2hrdDat M E sub srk hn φ).frame sub).dims.ACU ^ ((sr2hrdDat M E sub srk hn φ).frame sub).t) =
      (sr2lagPts (numJ := sr2hpySL E.x.n * nSub) (sr2hrdLay M E.x.n) φ sr2hreP).outer P :=
    fun P => sr2hrnp_outer _ _ _ (sr2hrePts _ (sr2lagPts (numJ := sr2hpySL E.x.n * nSub)
      (sr2hrdLay M E.x.n) φ sr2hreP)) sub P
  simp only [e]
  exact sr2hrnp_pts_le φ sr2hreP b

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the pointwise bin-size bound, part 3: numerics (`ModSr2HubRootBinN`)

Prefix `sr2hrnn`. At the root layout (`bw = M − ⌊M/10^8⌋` bit widths per block, `nB` blocks):

`labS · 2^OS · 17^dX ≤ 2^{nB·(W(y) + oS + W(xf))}` (`sr2hrnn_lab_le`), since
`ap + rl ≤ W(y)`, `sp + dXb = nJ` and `17^nJ ≤ 2^{W(xf)}`; and `oS ≤ 0.38635·bw`
(`sr2hrnn_oS_le`, the omitted-site source populations `5, 5, 5, 6, 7`). Hence
(`sr2hrnn_pts_le`), at every digit vector and every outer bin, once `log₂ n ≥ 100·M`:

`3·(n·P_b) ≤ 2^{⌊log₂ n·(bill − B* + 10⁻⁹)⌋}` (exponent `2 + 0.444 < 2.5136`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2hrnn_W_le (bw : ℕ) {q : ℚ} (hq : 0 ≤ q) : (sr2lakrW bw q : ℚ) ≤ bw * q :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hq)

theorem sr2hrnn_W_mono (bw : ℕ) {q r : ℚ} (h : q ≤ r) : sr2lakrW bw q ≤ sr2lakrW bw r :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem sr2hrnn_pop_masks (bw : ℕ) (sites : List (ℕ × ℚ)) :
    sr2lakrPop (sr2lakrMasks bw sites) =
      (sites.map fun s => sr2lakrW bw s.2 * Sr2lakTy.pop s.1).sum := by
  induction sites with
  | nil => rfl
  | cons s l ih =>
    unfold sr2lakrPop sr2lakrMasks at ih ⊢
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons]

/-- **Omitted source bits per block**: `oS ≤ 0.38635·bw`. -/
theorem sr2hrnn_oS_le (M : ℕ) : ((sr2hrtTy M).oS : ℚ) ≤ sr2hrtBw M * (7727 / 20000) := by
  show ((sr2lakrPop (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)) : ℕ) : ℚ) ≤ _
  unfold sr2lakrOM
  rw [sr2hrnn_pop_masks]
  have p1 : Sr2lakTy.pop 339 = 5 := by decide
  have p2 : Sr2lakTy.pop 295 = 5 := by decide
  have p3 : Sr2lakTy.pop 355 = 5 := by decide
  have p4 : Sr2lakTy.pop 1175 = 6 := by decide
  have p5 : Sr2lakTy.pop 1239 = 7 := by decide
  simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
    p4, p5]
  push_cast
  have w1 := sr2hrnn_W_le (sr2hrtBw M) (q := 379777009666697 / 10000000000000000) (by norm_num)
  have w2 := sr2hrnn_W_le (sr2hrtBw M) (q := 14327365341513 / 625000000000000) (by norm_num)
  have w3 := sr2hrnn_W_le (sr2hrtBw M) (q := 19657284252867 / 2500000000000000) (by norm_num)
  have w4 := sr2hrnn_W_le (sr2hrtBw M) (q := 8401696012601 / 1250000000000000) (by norm_num)
  have w5 := sr2hrnn_W_le (sr2hrtBw M) (q := 3142438556819 / 10000000000000000) (by norm_num)
  have hb : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
  nlinarith

/-- `ap + rl ≤ W(y)`. -/
theorem sr2hrnn_aprl_le (M : ℕ) :
    (sr2hrtTy M).ap + (sr2hrtTy M).rl ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y := by
  show sr2lakrAp srCert2Primary.aff (sr2hrtBw M) + (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y -
    sr2lakrAp srCert2Primary.aff (sr2hrtBw M) -
      Nat.clog 2 (17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M))) ≤ _
  have : sr2lakrAp srCert2Primary.aff (sr2hrtBw M) ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  omega

/-- `sp + dXb = nJ`. -/
theorem sr2hrnn_sp_dX (M : ℕ) : (sr2hrtTy M).sp + sr2hrtDXb M = (sr2hrtTy M).nJ := by
  show sr2lakrNJ srCert2Primary.aff (sr2hrtBw M) - sr2lakrDX srCert2Primary.aff (sr2hrtBw M) +
    sr2lakrDX srCert2Primary.aff (sr2hrtBw M) = sr2lakrNJ srCert2Primary.aff (sr2hrtBw M)
  have : sr2lakrDX srCert2Primary.aff (sr2hrtBw M) ≤ sr2lakrNJ srCert2Primary.aff (sr2hrtBw M) := by
    unfold sr2lakrDX sr2lakrNJ
    exact Nat.log_mono_right (Nat.pow_le_pow_right two_pos
      (sr2hrnn_W_mono _ (by norm_num [srCert2Primary])))
  omega

/-- `17^nJ ≤ 2^{W(xf)}`. -/
theorem sr2hrnn_nJ_le (M : ℕ) :
    17 ^ (sr2hrtTy M).nJ ≤ 2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf :=
  Nat.pow_log_le_self 17 (by positivity)

/-- **Label, omitted and hidden ranges of the root layout.** -/
theorem sr2hrnn_lab_le (M n : ℕ) :
    (sr2hrdLay M n).labS * 2 ^ (sr2hrdLay M n).OS * 17 ^ (sr2hrdLay M n).dX ≤
      2 ^ (sr2hplNB M n * (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS +
        sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf)) := by
  unfold Sr2lakLay.labS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL Sr2lakLay.OS
  rw [sr2hpl_tot, sr2hpl_tot, sr2hpl_tot, sr2hpl_tot]
  show 2 ^ (sr2hplNB M n * (sr2hrtTy M).ap) * 17 ^ (sr2hplNB M n * (sr2hrtTy M).sp) *
      2 ^ (sr2hplNB M n * (sr2hrtTy M).rl) * 2 ^ (sr2hplNB M n * (sr2hrtTy M).oS) *
      17 ^ (sr2hplNB M n * sr2hrtDXb M) ≤ _
  set B := sr2hplNB M n
  have e : 2 ^ (B * (sr2hrtTy M).ap) * 17 ^ (B * (sr2hrtTy M).sp) * 2 ^ (B * (sr2hrtTy M).rl) *
      2 ^ (B * (sr2hrtTy M).oS) * 17 ^ (B * sr2hrtDXb M) =
      2 ^ (B * ((sr2hrtTy M).ap + (sr2hrtTy M).rl + (sr2hrtTy M).oS)) *
        (17 ^ ((sr2hrtTy M).sp + sr2hrtDXb M)) ^ B := by
    rw [← pow_mul]; ring
  rw [e, sr2hrnn_sp_dX]
  calc _ ≤ 2 ^ (B * (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS)) *
        (2 ^ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf) ^ B :=
      Nat.mul_le_mul (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_left _ (by have := sr2hrnn_aprl_le M; omega)))
        (Nat.pow_le_pow_left (sr2hrnn_nJ_le M) _)
    _ = _ := by rw [← pow_mul]; ring

/-- The per-block exponent: `W(y) + oS + W(xf) ≤ M·c₁`, `c₁ = y + 0.38635 + xf`. -/
theorem sr2hrnn_blk_le (M : ℕ) :
    ((sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS +
        sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf : ℕ) : ℚ) ≤
      M * (srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf) := by
  have h1 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.y) (by norm_num [srCert2Primary])
  have h2 := sr2hrnn_oS_le M
  have h3 := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.xf) (by norm_num [srCert2Primary])
  have hbw : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hc : (0 : ℚ) ≤ srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf := by
    norm_num [srCert2Primary]
  push_cast
  calc _ ≤ (sr2hrtBw M : ℚ) * (srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf) := by
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hbw hc

/-- The bin exponent `bill − B* + 10⁻⁹ ≥ 2.51`. -/
theorem sr2hrnn_X_ge : (251 / 100 : ℚ) ≤ srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 := by
  have hb : sr2LSPrimaryRec.b ≤ 34 / 100 := by decide +kernel
  norm_num [srPrimaryBill2]
  linarith

/-- **The exponent count**: `2 + 2(L+1) + nB·(W(y) + oS + W(xf)) ≤ ⌊L·(bill − B* + 10⁻⁹)⌋` for
`L ≥ 100 M`. -/
theorem sr2hrnn_exp_le {M L : ℕ} (hM : 1 ≤ M) (hL : 100 * M ≤ L) (n : ℕ) (hn : Nat.log2 n = L) :
    2 + 2 * (L + 1) + sr2hplNB M n * (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y +
        (sr2hrtTy M).oS + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf) ≤
      srDyadicExpExact L (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
  have hX := sr2hrnn_X_ge
  have hX0 : (0 : ℚ) ≤ srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 := le_trans (by norm_num) hX
  rw [srDyadicExpExact_ge_iff L _ hX0]
  have hnB := sr2hpl_nB_M_le (M := M) (by omega) n
  rw [hn] at hnB
  have hB := sr2hrnn_blk_le M
  have hnBq : ((sr2hplNB M n : ℕ) : ℚ) * M ≤ (L + M) * (10 ^ 10 / (10 ^ 10 - 1)) := by
    have : (((10 ^ 10 - 1) * (M * sr2hplNB M n) : ℕ) : ℚ) ≤ ((10 ^ 10 * (L + M) : ℕ) : ℚ) := by
      exact_mod_cast hnB
    push_cast at this
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    norm_num at this ⊢; linarith
  have hc : srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf ≤ 444 / 1000 := by
    norm_num [srCert2Primary]
  have hc0 : (0 : ℚ) ≤ srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf := by
    norm_num [srCert2Primary]
  have hLq : (100 : ℚ) * M ≤ L := by exact_mod_cast hL
  have hMq : (1 : ℚ) ≤ M := by exact_mod_cast hM
  set c := srCert2Primary.aff.y + 7727 / 20000 + srCert2Primary.aff.xf
  set W := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf
  have hq : ((2 + 2 * (L + 1) + sr2hplNB M n * W : ℕ) : ℚ) ≤
      L * (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
    push_cast
    have h1 : ((sr2hplNB M n : ℕ) : ℚ) * (W : ℚ) ≤ ((sr2hplNB M n : ℕ) : ℚ) * (M * c) :=
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    have h2 : ((sr2hplNB M n : ℕ) : ℚ) * (M * c) ≤ ((L + M) * (10 ^ 10 / (10 ^ 10 - 1))) * c := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnBq hc0
    have h4 : ((L + M) * (10 ^ 10 / (10 ^ 10 - 1))) * c ≤ ((L + M) * (10 ^ 10 / (10 ^ 10 - 1))) * (444 / 1000) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have h3 : (L : ℚ) * (251 / 100) ≤ L * (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) :=
      mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
    nlinarith
  exact_mod_cast hq

/-- **The point part of an outer bin, pointwise**: `3·(n·P_b) ≤ 2^{⌊log₂ n·(bill − B* + 10⁻⁹)⌋}`
at every digit vector, once `log₂ n ≥ 100 M`. -/
theorem sr2hrnn_pts_le {M : ℕ} (hM : 1 ≤ M) (E : Sr2PlanEnv) (hL : 100 * M ≤ Nat.log2 E.x.n)
    {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hn : 0 < E.x.n)
    (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (b : ℕ) :
    3 * (E.x.n * sr2hrnmPb E ((sr2hrdDat M E sub srk hn φ).frame sub) b) ≤
      srExpSizeExact E.x.n (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
  have hP := sr2hrnp_pb_le M E sub srk hn φ b
  have hlab := sr2hrnn_lab_le M E.x.n
  have hexp := sr2hrnn_exp_le hM hL E.x.n rfl
  have hn2 : E.x.n < 2 ^ (Nat.log2 E.x.n + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  unfold srExpSizeExact
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos hexp)
  set W := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + (sr2hrtTy M).oS +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf
  have h1 : E.x.n * sr2hrnmPb E ((sr2hrdDat M E sub srk hn φ).frame sub) b ≤
      E.x.n * (E.x.n * 2 ^ (sr2hplNB M E.x.n * W)) :=
    Nat.mul_le_mul_left _ (hP.trans (Nat.mul_le_mul_left _ hlab))
  have h2 : E.x.n * (E.x.n * 2 ^ (sr2hplNB M E.x.n * W)) ≤
      2 ^ (Nat.log2 E.x.n + 1) * (2 ^ (Nat.log2 E.x.n + 1) * 2 ^ (sr2hplNB M E.x.n * W)) :=
    Nat.mul_le_mul hn2.le (Nat.mul_le_mul_right _ hn2.le)
  calc 3 * (E.x.n * sr2hrnmPb E ((sr2hrdDat M E sub srk hn φ).frame sub) b)
      ≤ 4 * (2 ^ (Nat.log2 E.x.n + 1) * (2 ^ (Nat.log2 E.x.n + 1) *
          2 ^ (sr2hplNB M E.x.n * W))) := by omega
    _ = 2 ^ (2 + 2 * (Nat.log2 E.x.n + 1) + sr2hplNB M E.x.n * W) := by ring

/-! ## Rows and middles from the entry dims -/

theorem sr2hrnn_A_fields :
    sr2hplA.l = 46961166110242990861 / 40000000000000000000 ∧ sr2hplA.w = 30468428252380774861 / 40000000000000000000 ∧
      sr2hplA.r = 2931033554384841 / 2500000000000000 ∧ sr2hplA.m = 1103879641593493 / 2500000000000000 ∧
      sr2hplA.d = 267168287715381 / 1000000000000000 := by
  have h := sr2hr_calls_fields
  rw [(Classical.choose_spec sr2hr_calls).1] at h
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩

theorem sr2hrnn_floor2 (M : ℕ) {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    ⌊(M : ℚ) * x⌋₊ + ⌊(M : ℚ) * y⌋₊ ≤ M := by
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) M) hx)
  have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) M) hy)
  have hM : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have : ((⌊(M : ℚ) * x⌋₊ + ⌊(M : ℚ) * y⌋₊ : ℕ) : ℚ) ≤ M := by
    push_cast; nlinarith
  exact_mod_cast this

/-- **Middles of a root entry**: `AB^t·ABU^t ≤ 2^{M·t·Σ ks}`. -/
theorem sr2hrnn_mid_le (M t : ℕ) (ks : List ℕ) :
    (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).AB ^ t *
        (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).ABU ^ t ≤
      2 ^ (M * (t * ks.sum)) := by
  rw [(sr2hr_rootEnt_dims (sr2hpl_menu M) ks).1]
  obtain ⟨-, h2, -, -, h5, -⟩ := sr2hr_powdims (ShareDims.ofAxes sr2hplA M) ks.sum t
  rw [h2, h5]
  simp only [ShareDims.ofAxes]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.add_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  rw [Nat.mul_comm t]
  refine Nat.mul_le_mul_right _ (sr2hrnn_floor2 M ?_ ?_ ?_)
  · obtain ⟨-, hw, -, hm, -⟩ := sr2hrnn_A_fields; rw [hw, hm]; norm_num
  · obtain ⟨-, -, -, hm, -⟩ := sr2hrnn_A_fields; rw [hm]; norm_num
  · obtain ⟨-, hw, -, hm, -⟩ := sr2hrnn_A_fields; rw [hw, hm]; norm_num

/-- **Rows of a root entry**: `AC^t·CU^t ≤ 2^{M·t·Σ ks}`. -/
theorem sr2hrnn_row_le (M t : ℕ) (ks : List ℕ) :
    (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).AC ^ t *
        (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).CU ^ t ≤
      2 ^ (M * (t * ks.sum)) := by
  rw [(sr2hr_rootEnt_dims (sr2hpl_menu M) ks).1]
  obtain ⟨-, -, h3, -, -, h6⟩ := sr2hr_powdims (ShareDims.ofAxes sr2hplA M) ks.sum t
  rw [h3, h6]
  simp only [ShareDims.ofAxes]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← Nat.add_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  rw [Nat.mul_comm t]
  refine Nat.mul_le_mul_right _ (sr2hrnn_floor2 M ?_ ?_ ?_)
  · obtain ⟨hl, -, hr, -, -⟩ := sr2hrnn_A_fields; rw [hl, hr]; norm_num
  · obtain ⟨-, -, -, -, hd⟩ := sr2hrnn_A_fields; rw [hd]; norm_num
  · obtain ⟨hl, -, hr, -, hd⟩ := sr2hrnn_A_fields; rw [hl, hr, hd]; norm_num

/-- **The entry exponent**: `M·t·Σ ks ≤ ⌊L·(bill − B* + 10⁻⁹)⌋` from `Sel.OK.ent`'s upper window. -/
theorem sr2hrnn_ent_exp_le {M L t K : ℕ} (hM : 1 ≤ M) (hL : 100 * M ≤ L)
    (hhi : 10 ^ 92 * (M * (t * K)) ≤ (10 ^ 92 + 1) * (L + 1) + 10 ^ 92 * M) :
    M * (t * K) ≤ srDyadicExpExact L (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
  have hX := sr2hrnn_X_ge
  have hX0 : (0 : ℚ) ≤ srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 := le_trans (by norm_num) hX
  rw [srDyadicExpExact_ge_iff L _ hX0]
  have h1 : M * (t * K) ≤ 2 * (L + 1) + M := by omega
  have hq : ((M * (t * K) : ℕ) : ℚ) ≤ L * (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
    have h1q : ((M * (t * K) : ℕ) : ℚ) ≤ 2 * (L + 1) + M := by exact_mod_cast h1
    have hLq : (100 : ℚ) * M ≤ L := by exact_mod_cast hL
    have hMq : (1 : ℚ) ≤ M := by exact_mod_cast hM
    have h3 : (L : ℚ) * (251 / 100) ≤ L * (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) :=
      mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
    linarith
  exact_mod_cast hq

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
# Planner hub: the mean of test 3 (number of outer bins), math half (`ModSr2HubRootBinO`)

Prefix `sr2hrno`. For any affine layout and pool count `nP`, the number of outer bins at `φ` is
`nOut φ = max 1 (NInvS · #RepsX φ)`. Burnside (`sr2lakso_fixX_le`) gives pointwise
`#RepsX φ · 17^{dX} ≤ 2^{17 mF} (1 + X φ)` with `X` the fixed-fraction test `sr2lateX`, whose
exact mean is `(17^{dX} − 1) Φ^{mF}` (`sr2late_X_mean`, `Φ = (1 + 16·2^{-16})/17 ≤ 1/16`). So
when `17^{dX} ≤ 16^{mF}`:

`E_φ nOut ≤ 1 + NInvS · θ`, `θ = 2 · 2^{17 mF} / 17^{dX}` (`sr2hrno_out_mean`),

and at the hub root (`sr2hrno_root_mean`) `mean(test 3) ≤ 1 + NInvS(n, nSub) · θ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lay

variable {lay : Sr2lakLay}

/-- **Burnside, pointwise**: `#RepsX · 17^{dX} ≤ 2^{17 mF} (1 + X)`. -/
theorem sr2hrno_reps_le (φ : Sr2lakDig lay) :
    ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 ^ (17 * lay.mF) * (1 + ((sr2lateX φ : ℚ) : ℝ)) := by
  let _ := sr2lagOrdS lay.mF
  have h := sr2lakso_fixX_le (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)
    (le_of_eq (sr2late_X_cast φ).symm)
  have e : sr2lagRepsX φ =
      univ.image (sr2laksoRep (srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)).F) := rfl
  rw [← e, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  push_cast at h
  exact h

theorem sr2hrno_phi_le : sr2lkmPhi ≤ 1 / 16 := by
  unfold sr2lkmPhi
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have : (2 : ℝ) ^ (-16 : ℤ) = 1 / 65536 := by norm_num
  rw [this]; norm_num

/-- `17^{dX} Φ^{mF} ≤ 1` when `17^{dX} ≤ 16^{mF}`. -/
theorem sr2hrno_phi_pow (h16 : 17 ^ lay.dX ≤ 16 ^ lay.mF) :
    (17 : ℝ) ^ lay.dX * sr2lkmPhi ^ lay.mF ≤ 1 := by
  have h0 := sr2lkmPhi_pos
  have h1 : sr2lkmPhi ^ lay.mF ≤ (1 / 16 : ℝ) ^ lay.mF := pow_le_pow_left₀ h0.le sr2hrno_phi_le _
  have h2 : (17 : ℝ) ^ lay.dX ≤ 16 ^ lay.mF := by exact_mod_cast h16
  calc (17 : ℝ) ^ lay.dX * sr2lkmPhi ^ lay.mF ≤ 16 ^ lay.mF * (1 / 16 : ℝ) ^ lay.mF :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- **Mean number of fixed representatives**: `E_φ #RepsX ≤ 2 · 2^{17 mF} / 17^{dX}`. -/
theorem sr2hrno_reps_mean (h16 : 17 ^ lay.dX ≤ 16 ^ lay.mF) :
    (∑ φ : Sr2lakDig lay, ((sr2lagRepsX φ).card : ℝ)) / (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      2 * 2 ^ (17 * lay.mF) / 17 ^ lay.dX := by
  have hc : (0 : ℝ) < Fintype.card (Sr2lakDig lay) := by
    have : 0 < Fintype.card (Sr2lakDig lay) := Fintype.card_pos_iff.mpr ⟨sr2lagZero lay⟩
    exact_mod_cast this
  have h17 : (0 : ℝ) < 17 ^ lay.dX := by positivity
  have hX := sr2late_X_mean (lay := lay)
  have hpp := sr2hrno_phi_pow h16
  have hmX : (∑ φ : Sr2lakDig lay, ((sr2lateX φ : ℚ) : ℝ)) ≤ Fintype.card (Sr2lakDig lay) := by
    have hle : ((17 ^ lay.dX - 1 : ℕ) : ℝ) * sr2lkmPhi ^ lay.mF ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg sr2lkmPhi_pos.le _)) hpp
      have : 17 ^ lay.dX - 1 ≤ 17 ^ lay.dX := Nat.sub_le _ _
      exact_mod_cast this
    rw [← hX] at hle
    rwa [div_le_one hc] at hle
  have hpt : ∀ φ : Sr2lakDig lay, ((sr2lagRepsX φ).card : ℝ) ≤
      2 ^ (17 * lay.mF) / 17 ^ lay.dX * (1 + ((sr2lateX φ : ℚ) : ℝ)) := by
    intro φ
    rw [div_mul_eq_mul_div, le_div_iff₀ h17]
    exact sr2hrno_reps_le φ
  rw [div_le_iff₀ hc]
  calc ∑ φ : Sr2lakDig lay, ((sr2lagRepsX φ).card : ℝ)
      ≤ ∑ φ : Sr2lakDig lay, 2 ^ (17 * lay.mF) / 17 ^ lay.dX * (1 + ((sr2lateX φ : ℚ) : ℝ)) :=
        Finset.sum_le_sum fun φ _ => hpt φ
    _ = 2 ^ (17 * lay.mF) / 17 ^ lay.dX *
          ((Fintype.card (Sr2lakDig lay) : ℝ) + ∑ φ : Sr2lakDig lay, ((sr2lateX φ : ℚ) : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
    _ ≤ 2 ^ (17 * lay.mF) / 17 ^ lay.dX *
          ((Fintype.card (Sr2lakDig lay) : ℝ) + Fintype.card (Sr2lakDig lay)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * 2 ^ (17 * lay.mF) / 17 ^ lay.dX * Fintype.card (Sr2lakDig lay) := by ring

/-- **Mean number of outer bins**: `E_φ max 1 (N · #RepsX) ≤ 1 + N · 2 · 2^{17 mF} / 17^{dX}`. -/
theorem sr2hrno_out_mean (N : ℕ) (h16 : 17 ^ lay.dX ≤ 16 ^ lay.mF) :
    (∑ φ : Sr2lakDig lay, ((max 1 (N * (sr2lagRepsX φ).card) : ℕ) : ℝ)) /
        (Fintype.card (Sr2lakDig lay) : ℝ) ≤
      1 + N * (2 * 2 ^ (17 * lay.mF) / 17 ^ lay.dX) := by
  have hc : (0 : ℝ) < Fintype.card (Sr2lakDig lay) := by
    have : 0 < Fintype.card (Sr2lakDig lay) := Fintype.card_pos_iff.mpr ⟨sr2lagZero lay⟩
    exact_mod_cast this
  have hpt : ∀ φ : Sr2lakDig lay, ((max 1 (N * (sr2lagRepsX φ).card) : ℕ) : ℝ) ≤
      1 + N * ((sr2lagRepsX φ).card : ℝ) := by
    intro φ
    have : max 1 (N * (sr2lagRepsX φ).card) ≤ 1 + N * (sr2lagRepsX φ).card := by omega
    exact_mod_cast this
  have hm := sr2hrno_reps_mean h16
  rw [div_le_iff₀ hc] at hm ⊢
  calc ∑ φ : Sr2lakDig lay, ((max 1 (N * (sr2lagRepsX φ).card) : ℕ) : ℝ)
      ≤ ∑ φ : Sr2lakDig lay, (1 + N * ((sr2lagRepsX φ).card : ℝ)) :=
        Finset.sum_le_sum fun φ _ => hpt φ
    _ = Fintype.card (Sr2lakDig lay) + N * ∑ φ : Sr2lakDig lay, ((sr2lagRepsX φ).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Finset.mul_sum]
    _ ≤ Fintype.card (Sr2lakDig lay) +
          N * (2 * 2 ^ (17 * lay.mF) / 17 ^ lay.dX * Fintype.card (Sr2lakDig lay)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    _ = _ := by ring

end Lay

/-- **The mean of test 3 at the hub root**: `mean ≤ 1 + NInvS · 2 · 2^{17 mF} / 17^{dX}`, given
`17^{dX} ≤ 16^{mF}` at the root layout. -/
theorem sr2hrno_root_mean (M : ℕ) (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (srk : Fin E.x.n → ℕ)
    (h16 : 17 ^ (sr2hrdLay M E.x.n).dX ≤ 16 ^ (sr2hrdLay M E.x.n).mF) :
    ((sr2hrdMean (sr2hrdOut M E sub srk) : ℚ) : ℝ) ≤
      1 + (sr2lagNInvS (sr2hrdLay M E.x.n) nSub : ℝ) *
        (2 * 2 ^ (17 * (sr2hrdLay M E.x.n).mF) / 17 ^ (sr2hrdLay M E.x.n).dX) := by
  rw [← sr2hrd_mean_cast]
  refine le_trans ?_ (sr2hrno_out_mean (sr2lagNInvS (sr2hrdLay M E.x.n) nSub) h16)
  have hc : (0 : ℝ) < Fintype.card (Sr2lakDig (sr2hrdLay M E.x.n)) := by
    have : 0 < Fintype.card (Sr2lakDig (sr2hrdLay M E.x.n)) :=
      Fintype.card_pos_iff.mpr ⟨sr2lagZero _⟩
    exact_mod_cast this
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun φ _ => ?_) hc.le
  unfold sr2hrdOut
  split_ifs with hn
  · have e : ((sr2hrdDat M E sub srk hn φ).frame sub).nOut =
        max 1 (sr2lagNInvS (sr2hrdLay M E.x.n) nSub * (sr2lagRepsX φ).card) := rfl
    rw [e]
    norm_cast
  · push_cast; positivity

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the mean of test 3, numerics (`ModSr2HubRootBinQ`)

Prefix `sr2hrnq`. At the root layout (`B = nB` blocks of width `bw = M − ⌊M/10^8⌋`), with the
sub-pool count `nSub ≤ 64·2^{⌊L·0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001⌋}` (`Sr2hrnSubB`) and `E = ⌊L·(B* + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⌋`:

`NInvS · 2^{17 mF} ≤ 2^{E−5} · 17^{dX}`   (`sr2hrnq_core`, `L ≥ 10^98 M`),

i.e. `θ₃ = 2·NInvS·2^{17 mF}/17^{dX} ≤ 2^{E−4}`. Write `NInvS = 2^{US}(⌊nSub/srcW⌋ + 1)`; then
* term A (`nSub/srcW`): rate `0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 − (1 − 10⁻⁸)(OS + y + x_X − FT) = B* + 1.2211·10⁻⁸`
  (the `(1 − 10⁻⁸)` is the width shrink `bw`; `labS·17^{dX} ≥ 2^{B(W(y) + W(x_X) − 6)}`);
* term B (`+1`): `US + 17 mF − W(x_X)·B`, rate `≤ max(17 m_F − x_X, 1 − p − y − OS + FT − x_X) = B*`.
Also `17^{dX} ≤ 16^{mF}` (`sr2hrnq_h16`), the hypothesis of the Burnside mean
(`sr2hrno_root_mean`). Together: **`Sr2hrnOutMean`** (`sr2hrn_outMean`, ModSr2HubRootBin).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2hrnq_W_ge (bw : ℕ) (q : ℚ) : (bw : ℚ) * q - 1 ≤ (sr2lakrW bw q : ℚ) := by
  have := Nat.lt_floor_add_one ((bw : ℚ) * q); unfold sr2lakrW; linarith

/-! ## Rates of the root type -/

/-- Fixed-site rates. -/
def sr2hrnqR1 : ℚ := 1091124180119 / 10000000000000000
def sr2hrnqR2 : ℚ := 37038143996823 / 10000000000000000
def sr2hrnqR3 : ℚ := 8022525283219 / 2000000000000000
def sr2hrnqR4 : ℚ := 1573714112873 / 250000000000000
def sr2hrnqR5 : ℚ := 10531526825889 / 2000000000000000
def sr2hrnqR6 : ℚ := 1193998336951 / 400000000000000

section Rates

variable (M : ℕ)

/-- The six fixed widths `W(bw, r_i)`. -/
abbrev sr2hrnqW (q : ℚ) : ℚ := (sr2lakrW (sr2hrtBw M) q : ℚ)

/-- **Fixed sites and fixed source bits** of a root block, exactly. -/
theorem sr2hrnq_F_eq :
    ((sr2hrtTy M).nF : ℚ) = sr2hrnqW M sr2hrnqR1 + sr2hrnqW M sr2hrnqR2 + sr2hrnqW M sr2hrnqR3 +
        sr2hrnqW M sr2hrnqR4 + sr2hrnqW M sr2hrnqR5 + sr2hrnqW M sr2hrnqR6 ∧
      ((sr2hrtTy M).fS : ℚ) = 8 * sr2hrnqW M sr2hrnqR1 + 12 * sr2hrnqW M sr2hrnqR2 +
        12 * sr2hrnqW M sr2hrnqR3 + 13 * sr2hrnqW M sr2hrnqR4 + 13 * sr2hrnqW M sr2hrnqR5 +
        14 * sr2hrnqW M sr2hrnqR6 := by
  have p1 : Sr2lakTy.pop 2973 = 8 := by decide
  have p2 : Sr2lakTy.pop 12271 = 12 := by decide
  have p3 : Sr2lakTy.pop 14079 = 12 := by decide
  have p4 : Sr2lakTy.pop 24063 = 13 := by decide
  have p5 : Sr2lakTy.pop 24543 = 13 := by decide
  have p6 : Sr2lakTy.pop 28671 = 14 := by decide
  constructor
  · show (((sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.F.sites).length : ℕ) : ℚ) = _
    rw [sr2lakry_masks_len]
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    simp only [sr2hrnqW, sr2hrnqR1, sr2hrnqR2, sr2hrnqR3, sr2hrnqR4, sr2hrnqR5, sr2hrnqR6]
    ring
  · show ((sr2lakrPop (sr2lakrMasks (sr2hrtBw M) srCert2Primary.aff.F.sites) : ℕ) : ℚ) = _
    rw [sr2hrnn_pop_masks]
    simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2,
      p3, p4, p5, p6]
    push_cast
    simp only [sr2hrnqW, sr2hrnqR1, sr2hrnqR2, sr2hrnqR3, sr2hrnqR4, sr2hrnqR5, sr2hrnqR6]
    ring

theorem sr2hrnq_W_bds (q : ℚ) (hq : 0 ≤ q) :
    (sr2hrtBw M : ℚ) * q - 1 ≤ sr2hrnqW M q ∧ sr2hrnqW M q ≤ sr2hrtBw M * q :=
  ⟨sr2hrnq_W_ge _ q, sr2hrnn_W_le _ hq⟩

/-- `fS ≤ 17 nF`. -/
theorem sr2hrnq_fS_le : (sr2hrtTy M).fS ≤ 17 * (sr2hrtTy M).nF := by
  obtain ⟨h1, h2⟩ := sr2hrnq_F_eq M
  have hw : ∀ q, 0 ≤ sr2hrnqW M q := fun q => Nat.cast_nonneg _
  have : ((sr2hrtTy M).fS : ℚ) ≤ 17 * (sr2hrtTy M).nF := by
    rw [h1, h2]
    have := hw sr2hrnqR1; have := hw sr2hrnqR2; have := hw sr2hrnqR3
    have := hw sr2hrnqR4; have := hw sr2hrnqR5; have := hw sr2hrnqR6
    linarith
  exact_mod_cast this


/-- The omitted source bits from below: `oS ≥ bw·OSr − 32`. -/
theorem sr2hrnq_oS_ge :
    (sr2hrtBw M : ℚ) * (5 * (379777009666697 / 10000000000000000) + 5 * (14327365341513 / 625000000000000) +
        5 * (19657284252867 / 2500000000000000) + 6 * (8401696012601 / 1250000000000000) +
        7 * (3142438556819 / 10000000000000000)) - 32 ≤ ((sr2hrtTy M).oS : ℚ) := by
  show _ ≤ ((sr2lakrPop (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)) : ℕ) : ℚ)
  unfold sr2lakrOM
  rw [sr2hrnn_pop_masks]
  have p1 : Sr2lakTy.pop 339 = 5 := by decide
  have p2 : Sr2lakTy.pop 295 = 5 := by decide
  have p3 : Sr2lakTy.pop 355 = 5 := by decide
  have p4 : Sr2lakTy.pop 1175 = 6 := by decide
  have p5 : Sr2lakTy.pop 1239 = 7 := by decide
  simp only [srCert2Primary, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, p1, p2, p3,
    p4, p5]
  push_cast
  have w1 := sr2hrnq_W_ge (sr2hrtBw M) (379777009666697 / 10000000000000000)
  have w2 := sr2hrnq_W_ge (sr2hrtBw M) (14327365341513 / 625000000000000)
  have w3 := sr2hrnq_W_ge (sr2hrtBw M) (19657284252867 / 2500000000000000)
  have w4 := sr2hrnq_W_ge (sr2hrtBw M) (8401696012601 / 1250000000000000)
  have w5 := sr2hrnq_W_ge (sr2hrtBw M) (3142438556819 / 10000000000000000)
  linarith

/-- The unused source bits: `uS + fS ≤ max(fS, W(1−p) − W(y) − oS)` (as rationals). -/
theorem sr2hrnq_uS_le :
    ((sr2hrtTy M).uS : ℚ) + (sr2hrtTy M).fS ≤
      max ((sr2hrtTy M).fS : ℚ) ((sr2lakrW (sr2hrtBw M) (1 - srCert2.p) : ℚ) -
        sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y - (sr2hrtTy M).oS) := by
  have e : (sr2hrtTy M).uS = sr2lakrW (sr2hrtBw M) (1 - srCert2.p) -
      sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y - (sr2hrtTy M).fS - (sr2hrtTy M).oS := rfl
  rw [e]
  by_cases h : (sr2hrtTy M).fS + (sr2hrtTy M).oS + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y ≤
      sr2lakrW (sr2hrtBw M) (1 - srCert2.p)
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [show sr2lakrW (sr2hrtBw M) (1 - srCert2.p) - sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y -
      (sr2hrtTy M).fS - (sr2hrtTy M).oS = 0 by omega]
    simp

end Rates

/-! ## Per-block label and hidden bounds -/

/-- `2^{W(x_X)} ≤ 32·17^{dXb}` and `17^{dXb} ≤ 2^{W(x_X)}`, `x_X = k − y − t − z`. -/
theorem sr2hrnq_dX (M : ℕ) :
    2 ^ sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t -
        srCert2Primary.aff.z) ≤ 32 * 17 ^ sr2hrtDXb M ∧
      17 ^ sr2hrtDXb M ≤ 2 ^ sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
        srCert2Primary.aff.t - srCert2Primary.aff.z) := by
  unfold sr2hrtDXb sr2lakrDX
  refine ⟨?_, Nat.pow_log_le_self 17 (by positivity)⟩
  have h := Nat.lt_pow_succ_log_self (b := 17) (by norm_num)
    (2 ^ sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z))
  rw [pow_succ] at h
  omega

/-- **Label bits and hidden digits of a block**: `2^{W(y) + W(x_X)} ≤ 64 · 2^{ap+rl} · 17^{sp+dXb}`. -/
theorem sr2hrnq_lab_blk (M : ℕ) :
    2 ^ (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + sr2lakrW (sr2hrtBw M)
        (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t - srCert2Primary.aff.z)) ≤
      64 * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * 17 ^ ((sr2hrtTy M).sp + sr2hrtDXb M)) := by
  have hsp : (sr2hrtTy M).sp = sr2lakrSp srCert2Primary.aff (sr2hrtBw M) := rfl
  rw [hsp]
  set c := Nat.clog 2 (17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M)) with hc
  have hrl : sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y ≤ (sr2hrtTy M).ap + (sr2hrtTy M).rl + c := by
    show _ ≤ sr2lakrAp srCert2Primary.aff (sr2hrtBw M) + (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y -
      sr2lakrAp srCert2Primary.aff (sr2hrtBw M) -
        Nat.clog 2 (17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M))) + c
    omega
  have hcl : 2 ^ c ≤ 2 * 17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M) := by
    rcases Nat.lt_or_ge 1 (17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M)) with h1 | h1
    · have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      rw [Nat.pred_eq_sub_one] at h
      have hc0 : 0 < c := Nat.clog_pos (by norm_num) h1
      calc 2 ^ c = 2 * 2 ^ (c - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * 17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M) := by rw [← hc] at h; omega
    · have h0 : c = 0 := by rw [hc]; exact Nat.clog_of_right_le_one h1 _
      rw [h0]; have := Nat.one_le_pow (sr2lakrSp srCert2Primary.aff (sr2hrtBw M)) 17 (by norm_num)
      omega
  obtain ⟨hx, -⟩ := sr2hrnq_dX M
  calc 2 ^ (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + sr2lakrW (sr2hrtBw M)
        (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t - srCert2Primary.aff.z))
      ≤ 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl + c) * (32 * 17 ^ sr2hrtDXb M) := by
        rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hrl) hx
    _ = 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * 2 ^ c * (32 * 17 ^ sr2hrtDXb M) := by
        rw [pow_add]
    _ ≤ 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).rl) * (2 * 17 ^ sr2lakrSp srCert2Primary.aff (sr2hrtBw M)) *
          (32 * 17 ^ sr2hrtDXb M) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcl)
    _ = _ := by rw [pow_add]; ring

/-! ## The layout totals -/

section Tot

variable (M n : ℕ)

theorem sr2hrnq_tot (f : Sr2lakTy → ℕ) :
    (sr2hrdLay M n).tot f = sr2hplNB M n * f (sr2hrtTy M) := sr2hpl_tot _ _ _ _ _ f

/-- `2^{B(W(y) + W(x_X))} ≤ 64^B · labS · 17^{dX}`. -/
theorem sr2hrnq_lab_le :
    2 ^ (sr2hplNB M n * (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + sr2lakrW (sr2hrtBw M)
        (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t - srCert2Primary.aff.z))) ≤
      64 ^ sr2hplNB M n * ((sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX) := by
  unfold Sr2lakLay.labS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL
  rw [sr2hrnq_tot, sr2hrnq_tot, sr2hrnq_tot]
  show _ ≤ 64 ^ sr2hplNB M n * (2 ^ (sr2hplNB M n * (sr2hrtTy M).ap) *
      17 ^ (sr2hplNB M n * (sr2hrtTy M).sp) * 2 ^ (sr2hplNB M n * (sr2hrtTy M).rl) *
      17 ^ (sr2hplNB M n * sr2hrtDXb M))
  have h := Nat.pow_le_pow_left (sr2hrnq_lab_blk M) (sr2hplNB M n)
  calc _ = (2 ^ (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + sr2lakrW (sr2hrtBw M)
        (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t -
          srCert2Primary.aff.z))) ^ sr2hplNB M n := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := h
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring

/-- `17^{dX} ≤ 16^{mF}` at the root layout (`bw ≥ 600`). -/
theorem sr2hrnq_h16 (hbw : 600 ≤ sr2hrtBw M) :
    17 ^ (sr2hrdLay M n).dX ≤ 16 ^ (sr2hrdLay M n).mF := by
  unfold Sr2lakLay.mF
  rw [sr2hrnq_tot]
  show 17 ^ (sr2hplNB M n * sr2hrtDXb M) ≤ 16 ^ (sr2hplNB M n * (sr2hrtTy M).nF)
  rw [Nat.mul_comm (sr2hplNB M n), pow_mul, Nat.mul_comm (sr2hplNB M n), pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  refine (sr2hrnq_dX M).2.trans ?_
  rw [show (16 : ℕ) ^ (sr2hrtTy M).nF = 2 ^ (4 * (sr2hrtTy M).nF) by rw [pow_mul]; norm_num]
  refine Nat.pow_le_pow_right two_pos ?_
  have hF := (sr2hrnq_F_eq M).1
  have hb : (600 : ℚ) ≤ sr2hrtBw M := by exact_mod_cast hbw
  have w1 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR1
  have w2 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR2
  have w3 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR3
  have w4 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR4
  have w5 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR5
  have w6 := sr2hrnq_W_ge (sr2hrtBw M) sr2hrnqR6
  have wx := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.k - srCert2Primary.aff.y -
    srCert2Primary.aff.t - srCert2Primary.aff.z) (by norm_num [srCert2Primary])
  have : ((sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z) : ℕ) : ℚ) ≤ 4 * (sr2hrtTy M).nF := by
    rw [hF]
    simp only [sr2hrnqW, sr2hrnqR1, sr2hrnqR2, sr2hrnqR3, sr2hrnqR4, sr2hrnqR5, sr2hrnqR6] at *
    norm_num [srCert2Primary] at wx ⊢
    linarith
  exact_mod_cast this

end Tot

/-! ## The core inequality -/


theorem sr2hrnq_Bstar : (13321766305757009139 / 40000000000000000000 : ℚ) ≤ sr2LSPrimaryRec.b := by
  decide +kernel

theorem sr2hrnq_p : srCert2.p = 799647887 / 2500000000 := by
  rw [srCert2_params.2.1]; rfl

theorem sr2hrnq_y : srCert2Primary.aff.y = 20647941 / 2500000000 := by norm_num [srCert2Primary]

theorem sr2hrnq_xX : srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t -
    srCert2Primary.aff.z = 1889701247522990861 / 40000000000000000000 := by norm_num [srCert2Primary]

/-- Per-block facts for term A: `6 + 17 nF − oS − fS − W(y) − W(x_X) ≤ 40 − bw·c₂`. -/
theorem sr2hrnq_blkA (M : ℕ) :
    6 + 17 * ((sr2hrtTy M).nF : ℚ) - (sr2hrtTy M).oS - (sr2hrtTy M).fS -
        (sr2lakrW (sr2hrtBw M) (20647941 / 2500000000) : ℚ) -
        (sr2lakrW (sr2hrtBw M) (1889701247522990861 / 40000000000000000000) : ℚ) ≤
      40 - (sr2hrtBw M : ℚ) * (5 * (379777009666697 / 10000000000000000) +
        5 * (14327365341513 / 625000000000000) + 5 * (19657284252867 / 2500000000000000) +
        6 * (8401696012601 / 1250000000000000) + 7 * (3142438556819 / 10000000000000000) +
        20647941 / 2500000000 + 1889701247522990861 / 40000000000000000000 -
        (9 * (1091124180119 / 10000000000000000) + 5 * (37038143996823 / 10000000000000000) +
          5 * (8022525283219 / 2000000000000000) + 4 * (1573714112873 / 250000000000000) +
          4 * (10531526825889 / 2000000000000000) + 3 * (1193998336951 / 400000000000000))) := by
  obtain ⟨hnF, hfS⟩ := sr2hrnq_F_eq M
  have hoS := sr2hrnq_oS_ge M
  have y1 := sr2hrnq_W_ge (sr2hrtBw M) (20647941 / 2500000000)
  have x1 := sr2hrnq_W_ge (sr2hrtBw M) (1889701247522990861 / 40000000000000000000)
  obtain ⟨-, a2⟩ := sr2hrnq_W_bds M sr2hrnqR1 (by norm_num [sr2hrnqR1])
  obtain ⟨-, b2⟩ := sr2hrnq_W_bds M sr2hrnqR2 (by norm_num [sr2hrnqR2])
  obtain ⟨-, c2⟩ := sr2hrnq_W_bds M sr2hrnqR3 (by norm_num [sr2hrnqR3])
  obtain ⟨-, d2⟩ := sr2hrnq_W_bds M sr2hrnqR4 (by norm_num [sr2hrnqR4])
  obtain ⟨-, e2⟩ := sr2hrnq_W_bds M sr2hrnqR5 (by norm_num [sr2hrnqR5])
  obtain ⟨-, f2⟩ := sr2hrnq_W_bds M sr2hrnqR6 (by norm_num [sr2hrnqR6])
  rw [hnF, hfS]
  unfold sr2hrnqR1 sr2hrnqR2 sr2hrnqR3 sr2hrnqR4 sr2hrnqR5 sr2hrnqR6 at *
  linarith

/-- Per-block facts for term B: `uS + 17 nF + 5 − W(x_X) ≤ 40 + bw·B*`. -/
theorem sr2hrnq_blkB (M : ℕ) :
    ((sr2hrtTy M).uS : ℚ) + 17 * (sr2hrtTy M).nF + 5 -
        (sr2lakrW (sr2hrtBw M) (1889701247522990861 / 40000000000000000000) : ℚ) ≤
      40 + (sr2hrtBw M : ℚ) * (13321766305757009139 / 40000000000000000000) := by
  obtain ⟨hnF, hfS⟩ := sr2hrnq_F_eq M
  have hoS := sr2hrnq_oS_ge M
  have huS := sr2hrnq_uS_le M
  rw [sr2hrnq_p, sr2hrnq_y] at huS
  have y1 := sr2hrnq_W_ge (sr2hrtBw M) (20647941 / 2500000000)
  have x1 := sr2hrnq_W_ge (sr2hrtBw M) (1889701247522990861 / 40000000000000000000)
  have p2 := sr2hrnn_W_le (sr2hrtBw M) (q := 1 - 799647887 / 2500000000) (by norm_num)
  obtain ⟨-, a2⟩ := sr2hrnq_W_bds M sr2hrnqR1 (by norm_num [sr2hrnqR1])
  obtain ⟨-, b2⟩ := sr2hrnq_W_bds M sr2hrnqR2 (by norm_num [sr2hrnqR2])
  obtain ⟨-, c2⟩ := sr2hrnq_W_bds M sr2hrnqR3 (by norm_num [sr2hrnqR3])
  obtain ⟨-, d2⟩ := sr2hrnq_W_bds M sr2hrnqR4 (by norm_num [sr2hrnqR4])
  obtain ⟨-, e2⟩ := sr2hrnq_W_bds M sr2hrnqR5 (by norm_num [sr2hrnqR5])
  obtain ⟨-, f2⟩ := sr2hrnq_W_bds M sr2hrnqR6 (by norm_num [sr2hrnqR6])
  rcases le_max_iff.mp huS with h | h
  · rw [hnF] at ⊢; rw [hfS] at h
    unfold sr2hrnqR1 sr2hrnqR2 sr2hrnqR3 sr2hrnqR4 sr2hrnqR5 sr2hrnqR6 at *
    linarith
  · rw [hnF] at ⊢; rw [hfS] at h
    unfold sr2hrnqR1 sr2hrnqR2 sr2hrnqR3 sr2hrnqR4 sr2hrnqR5 sr2hrnqR6 at *
    linarith

/-- **The exponent facts**, `L ≥ 10^98 M`, `M ≥ 10^12`, `E = ⌊L(B* + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⌋`. -/
theorem sr2hrnq_exps {M L : ℕ} (hM : 10 ^ 98 ≤ M) (hL : 10 ^ 98 * M ≤ L) (n : ℕ)
    (hn : Nat.log2 n = L) :
    6 ≤ srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧
    12 + L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + 6 * sr2hplNB M n + sr2hplNB M n * (17 * (sr2hrtTy M).nF) ≤
        srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
          sr2hplNB M n * (sr2hrtTy M).oS + sr2hplNB M n * (sr2hrtTy M).fS +
          sr2hplNB M n * (sr2lakrW (sr2hrtBw M) (20647941 / 2500000000) +
            sr2lakrW (sr2hrtBw M) (1889701247522990861 / 40000000000000000000)) ∧
      sr2hplNB M n * ((sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF) + 5 * sr2hplNB M n + 6 ≤
        srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
          sr2hplNB M n * sr2lakrW (sr2hrtBw M) (1889701247522990861 / 40000000000000000000) := by
  have hb := sr2hrnq_Bstar
  have hr0 : (0 : ℚ) ≤ sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by linarith
  have hE : (L : ℚ) * (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) <
      (srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) + 1 := by
    generalize sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = r at hr0 ⊢
    have hE' := srDyadicExpExact_lt_succ L hr0
    have e : (((L : ℚ) * r : ℚ) : ℝ) < (((srDyadicExpExact L r : ℚ) + 1 : ℚ) : ℝ) := by
      push_cast; exact hE'
    exact_mod_cast e
  set E := srDyadicExpExact L (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg _
  have hEq : (L : ℚ) * (13321766305757009139 / 40000000000000000000 + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) < E + 1 := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hb (21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) hL0
    linarith
  have hnB := sr2hpl_nB (M := M) (by omega) n
  have hB1 := sr2hpl_nB_pos (M := M) (by omega) n
  rw [hn] at hnB
  set B := sr2hplNB M n
  set bw := sr2hrtBw M
  have hBW1 : ((L : ℚ) + 1) ≤ bw * B := by exact_mod_cast hnB.1
  have hBW2 : (bw : ℚ) * B ≤ L + bw := by exact_mod_cast hnB.2
  have hMq : (10 ^ 98 : ℚ) ≤ M := by exact_mod_cast hM
  have hLq : (10 ^ 98 : ℚ) * M ≤ L := by exact_mod_cast hL
  have hB0 : (0 : ℚ) ≤ B := Nat.cast_nonneg _
  have hBq1 : (1 : ℚ) ≤ B := by exact_mod_cast hB1
  have hbw1 : (bw : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hP1 : (B : ℚ) * bw ≤ L + M := by rw [mul_comm]; linarith
  have hP2 : (L : ℚ) + 1 ≤ B * bw := by rw [mul_comm]; exact hBW1
  have hBB : (10 ^ 98 - 10 ^ 5 : ℚ) * B ≤ L + M := by
    have hb : (10 ^ 98 - 10 ^ 5 : ℚ) ≤ bw := by
      norm_num
      have he : 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000 ≤ bw := by
        have h3 := sr2hpl_bw_ge_fine M
        change (10 ^ 93 - 1) * M ≤ 10 ^ 93 * bw at h3
        omega
      exact_mod_cast he
    exact (mul_le_mul_of_nonneg_right hb hB0).trans (by linarith)
  have hF0 : ((L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 : ℕ) : ℚ) ≤ L * (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
    have := Nat.cast_div_le (α := ℚ) (m := L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (n := 10 ^ 98)
    push_cast at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (6 : ℚ) ≤ E := by nlinarith
    exact_mod_cast this
  · have hA := mul_le_mul_of_nonneg_left (sr2hrnq_blkA M) hB0
    have : ((12 + L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + 6 * B + B * (17 * (sr2hrtTy M).nF) : ℕ) : ℚ) ≤
        ((E + B * (sr2hrtTy M).oS + B * (sr2hrtTy M).fS + B * (sr2lakrW bw (20647941 / 2500000000) +
          sr2lakrW bw (1889701247522990861 / 40000000000000000000)) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this
  · have hB' := mul_le_mul_of_nonneg_left (sr2hrnq_blkB M) hB0
    have : ((B * ((sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF) + 5 * B + 6 : ℕ) : ℚ) ≤
        ((E + B * sr2lakrW bw (1889701247522990861 / 40000000000000000000) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- Generic combination: `u (⌊N/r⌋ + 1) f ≤ 2 G d` from `u N f ≤ G r d` and `u f ≤ G d`. -/
theorem sr2hrnq_comb2 {u r N f G d : ℕ} (hr : 0 < r) (hA : u * N * f ≤ G * r * d)
    (hB : u * f ≤ G * d) : u * (N / r + 1) * f ≤ 2 * G * d := by
  have h1 : u * (N / r) * f ≤ G * d := by
    refine Nat.le_of_mul_le_mul_right ?_ hr
    calc u * (N / r) * f * r = u * (N / r * r) * f := by ring
      _ ≤ u * N * f := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self N r))
      _ ≤ G * r * d := hA
      _ = G * d * r := by ring
  calc u * (N / r + 1) * f = u * (N / r) * f + u * f := by ring
    _ ≤ G * d + G * d := Nat.add_le_add h1 hB
    _ = 2 * G * d := by ring

/-- **The core inequality**: `32 · NInvS · 2^{17 mF} ≤ 2^E · 17^{dX}`, `E = ⌊L(B* + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⌋`,
for `M ≥ 10^12`, `L ≥ 10^98 M` and `nSub ≤ 64·2^{⌊L·0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001⌋}`. -/
theorem sr2hrnq_core {M n nSub : ℕ} (hM : 10 ^ 98 ≤ M) (hL : 10 ^ 98 * M ≤ Nat.log2 n)
    (hS : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :
    32 * (sr2lagNInvS (sr2hrdLay M n) nSub * 2 ^ (17 * (sr2hrdLay M n).mF)) ≤
      2 ^ srDyadicExpExact (Nat.log2 n) (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) *
        17 ^ (sr2hrdLay M n).dX := by
  obtain ⟨h6, hA, hB⟩ := sr2hrnq_exps hM hL n rfl
  set E := srDyadicExpExact (Nat.log2 n) (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  set B := sr2hplNB M n
  set G := 2 ^ (E - 6)
  have hG : 2 ^ E = 64 * G := by
    rw [show E = (E - 6) + 6 by omega, pow_add]; norm_num [G]; ring
  have hmF : (sr2hrdLay M n).mF = B * (sr2hrtTy M).nF := sr2hrnq_tot M n _
  have hdX : (sr2hrdLay M n).dX = B * sr2hrtDXb M := rfl
  have hUS : (sr2hrdLay M n).US = B * (sr2hrtTy M).uS := sr2hrnq_tot M n _
  have hOS : (sr2hrdLay M n).OS = B * (sr2hrtTy M).oS := sr2hrnq_tot M n _
  have hFS : (sr2hrdLay M n).FS = B * (sr2hrtTy M).fS := sr2hrnq_tot M n _
  have hlab := sr2hrnq_lab_le M n
  rw [sr2hrnq_xX, sr2hrnq_y] at hlab
  have hdx := (sr2hrnq_dX M).1
  rw [sr2hrnq_xX] at hdx
  set Wy := sr2lakrW (sr2hrtBw M) (20647941 / 2500000000)
  set Wx := sr2lakrW (sr2hrtBw M) (1889701247522990861 / 40000000000000000000)
  have h64 : 0 < 64 ^ B := by positivity
  have h32 : 0 < 32 ^ B := by positivity
  -- term A
  have tA : 2 ^ (sr2hrdLay M n).US * nSub * 2 ^ (17 * (sr2hrdLay M n).mF) ≤
      G * (sr2hrdLay M n).srcW * 17 ^ (sr2hrdLay M n).dX := by
    have key : nSub * 2 ^ (17 * (sr2hrdLay M n).mF) ≤
        G * 2 ^ (sr2hrdLay M n).OS * 2 ^ (sr2hrdLay M n).FS *
          ((sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX) := by
      refine Nat.le_of_mul_le_mul_right ?_ h64
      have hexp : 6 + Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + B * (17 * (sr2hrtTy M).nF) + 6 * B ≤
          (E - 6) + B * (sr2hrtTy M).oS + B * (sr2hrtTy M).fS + B * (Wy + Wx) := by omega
      calc nSub * 2 ^ (17 * (sr2hrdLay M n).mF) * 64 ^ B
          ≤ (64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) * 2 ^ (17 * (sr2hrdLay M n).mF) * 64 ^ B :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
        _ = 2 ^ (6 + Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 + B * (17 * (sr2hrtTy M).nF) + 6 * B) := by
            rw [hmF, pow_add, pow_add, pow_add, pow_mul 2 6 B]; norm_num; ring_nf
        _ ≤ 2 ^ ((E - 6) + B * (sr2hrtTy M).oS + B * (sr2hrtTy M).fS + B * (Wy + Wx)) :=
            Nat.pow_le_pow_right two_pos hexp
        _ = G * 2 ^ (sr2hrdLay M n).OS * 2 ^ (sr2hrdLay M n).FS * 2 ^ (B * (Wy + Wx)) := by
            rw [hOS, hFS, pow_add, pow_add, pow_add]
        _ ≤ G * 2 ^ (sr2hrdLay M n).OS * 2 ^ (sr2hrdLay M n).FS *
              (64 ^ B * ((sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX)) :=
            Nat.mul_le_mul_left _ hlab
        _ = _ := by ring
    unfold Sr2lakLay.srcW
    calc 2 ^ (sr2hrdLay M n).US * nSub * 2 ^ (17 * (sr2hrdLay M n).mF)
        = 2 ^ (sr2hrdLay M n).US * (nSub * 2 ^ (17 * (sr2hrdLay M n).mF)) := by ring
      _ ≤ 2 ^ (sr2hrdLay M n).US * (G * 2 ^ (sr2hrdLay M n).OS * 2 ^ (sr2hrdLay M n).FS *
          ((sr2hrdLay M n).labS * 17 ^ (sr2hrdLay M n).dX)) := Nat.mul_le_mul_left _ key
      _ = _ := by ring
  -- term B
  have tB : 2 ^ (sr2hrdLay M n).US * 2 ^ (17 * (sr2hrdLay M n).mF) ≤
      G * 17 ^ (sr2hrdLay M n).dX := by
    refine Nat.le_of_mul_le_mul_right ?_ h32
    have hexp : B * ((sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF) + 5 * B ≤ (E - 6) + B * Wx := by
      omega
    have hx : 2 ^ (B * Wx) ≤ 32 ^ B * 17 ^ (sr2hrdLay M n).dX := by
      rw [hdX, Nat.mul_comm B Wx, Nat.mul_comm B (sr2hrtDXb M), pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hdx B
    calc 2 ^ (sr2hrdLay M n).US * 2 ^ (17 * (sr2hrdLay M n).mF) * 32 ^ B
        = 2 ^ (B * ((sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF) + 5 * B) := by
          rw [hUS, hmF, pow_add, pow_mul 2 5 B]; norm_num; ring_nf
      _ ≤ 2 ^ ((E - 6) + B * Wx) := Nat.pow_le_pow_right two_pos hexp
      _ = G * 2 ^ (B * Wx) := by rw [pow_add]
      _ ≤ G * (32 ^ B * 17 ^ (sr2hrdLay M n).dX) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring
  have hsrc : 0 < (sr2hrdLay M n).srcW := by unfold Sr2lakLay.srcW Sr2lakLay.labS; positivity
  have hc := sr2hrnq_comb2 hsrc tA tB
  unfold sr2lagNInvS
  rw [hG]
  calc 32 * (2 ^ (sr2hrdLay M n).US * (nSub / (sr2hrdLay M n).srcW + 1) *
        2 ^ (17 * (sr2hrdLay M n).mF)) ≤ 32 * (2 * G * 17 ^ (sr2hrdLay M n).dX) :=
        Nat.mul_le_mul_left _ hc
    _ = 64 * G * 17 ^ (sr2hrdLay M n).dX := by ring

/-- **θ₃ bound** (ℚ): `2·NInvS·2^{17 mF}/17^{dX} ≤ 2^E/16`, and `32 ≤ 2^E`. -/
theorem sr2hrnq_theta {M n nSub : ℕ} (hM : 10 ^ 98 ≤ M) (hL : 10 ^ 98 * M ≤ Nat.log2 n)
    (hS : nSub ≤ 64 * 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :
    2 * (sr2lagNInvS (sr2hrdLay M n) nSub : ℚ) * 2 ^ (17 * (sr2hrdLay M n).mF) /
        17 ^ (sr2hrdLay M n).dX ≤
      (srExpSizeExact n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) / 16 ∧
    (32 : ℚ) ≤ srExpSizeExact n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
  have hc := sr2hrnq_core hM hL hS
  have h6 := (sr2hrnq_exps hM hL n rfl).1
  unfold srExpSizeExact
  have hd : (0 : ℚ) < 17 ^ (sr2hrdLay M n).dX := by positivity
  constructor
  · rw [div_le_div_iff₀ hd (by norm_num)]
    push_cast
    have : ((32 * (sr2lagNInvS (sr2hrdLay M n) nSub * 2 ^ (17 * (sr2hrdLay M n).mF)) : ℕ) : ℚ) ≤
        ((2 ^ srDyadicExpExact (Nat.log2 n) (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) *
          17 ^ (sr2hrdLay M n).dX : ℕ) : ℚ) := by exact_mod_cast hc
    push_cast at this
    linarith
  · have : 2 ^ 5 ≤ 2 ^ srDyadicExpExact (Nat.log2 n) (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :=
      Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast this


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: `Sr2hrbBinScale` from test 3 and the pointwise bin bound (`ModSr2HubRootBin`)

Prefix `sr2hrn`.
The pieces are:

* `sr2hrn_outMean : Sr2hrnOutMean`: `7·θ₃ ≤ (log₂ n + 1)^k · 2^{⌊log₂ n·(B* + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⌋}`, where
  `θ₃ = sr2hrdTh3 = 1 + 2·NInvS·2^{17 mF}/17^{dX}` and `nSub ≤ 64·2^{⌊L·0.68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001⌋}` (`Sr2hrnSubB`),
  for `M ≥ 10^12` and `L ≥ 10^98 M`. Numerics are in ModSr2HubRootBinQ (`sr2hrnq_core`, `sr2hrnq_theta`).
* `sr2hrn_outTh : Sr2hrdOutTh`: `mean(test 3) ≤ θ₃`. This is the Burnside mean `sr2hrno_root_mean`
  (ModSr2HubRootBinO) plus `17^{dX} ≤ 16^{mF}` (`sr2hrnq_h16`, `bw ≥ 600`).
* `sr2hrn_binPt`: at EVERY digit vector the outer-bin size
  (`#queries + nRow + nMid + totalL + #donors`) is `≤ (log₂ n + 1)^k · 2^{⌊log₂ n·(bill − B* + 10⁻⁹)⌋}`
  (needs `L ≥ 100 M`). P_b ≤ n·labS·2^{OS}·17^{dX} by the injectivity of the pool word
  (ModSr2HubRootBinP); nRow, nMid ≤ 2^{M t Σks} from FrameOK and the root-entry dims;
  numerics are in ModSr2HubRootBinN. Test 4 (BinMax) is not used.
* `sr2hrn_subCtx : Sr2hrnSubCtx` = the Sel4 clause `OK.hnSub`.

The deterministic clauses of `BinScale` come from the selection rule: the menu entry (`OK.ent`),
`2^w ≤ 16·qWinLo` (`hq`, `hwinHi`), `Bd ≤ 2^{2(log₂ n + 1)}` (`OK.hBd`, `k ≥ 2`) and
`nMid ≤ AB^t·ABU^t` (`G.Ok.hframe`). The bin sizes of the plan are exactly `sr2hrdBinSize`
(`sr2hrn_size`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **The sub-pool count bound** (main-approved A'): `nSub ≤ 64·2^{⌊log₂ n·68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001/10^98⌋}`.
The RAM half supplies it (`Sel.OK`): chunks of size `2^{⌊p log₂ n⌋}` of each input pool,
`nPools ≤ 16K` and `kThreshNum = 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001`. -/
def Sr2hrnSubB (E : Sr2PlanEnv) (nSub : ℕ) : Prop :=
  nSub ≤ 64 * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)

def Sr2hrnSubCtx : Prop :=
  ∀ (M : ℕ) (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools), Sr2hrbCtx M E p S orig → Sr2hrnSubB E S.nSub

def Sr2hrnOutMean : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub), Sr2hrmPool E sub → Sr2hrnSubB E nSub →
      7 * sr2hrdTh3 M E nSub ≤
        (((Nat.log2 E.x.n + 1) ^ k *
          srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℕ) : ℚ)

/-! ## 2. Bin sizes of the plan are `sr2hrdBinSize` -/

theorem sr2hrn_len_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (l : List (α × β)) (hl : l.Nodup) (P : α × β → Prop) [DecidablePred P]
    (h : ∀ q, q ∈ l ↔ P q) : l.length = (univ.filter P).card := by
  rw [← List.toFinset_card_of_nodup hl]
  congr 1
  ext q; simp [h]

theorem sr2hrn_fm_len {R m : ℕ} (P : Fin R → Fin m → Prop) [∀ r s, Decidable (P r s)] :
    ((List.finRange R).flatMap fun r =>
        ((List.finRange m).filter fun s => decide (P r s)).map fun s => (r, s)).length =
      (univ.filter fun q : Fin R × Fin m => P q.1 q.2).card := by
  apply sr2hrn_len_card
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ => ((List.nodup_finRange m).filter _).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange R).pairwise_of_forall_ne fun r₁ _ r₂ _ hne => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
    exact hne (Prod.mk.inj h).1.symm
  · rintro ⟨r, s⟩; simp

section Size

variable {E : Sr2PlanEnv} {nPools nSub : ℕ} (Fr : Sr2hpxFr E nSub)
  (sub : Fin E.x.n → Fin nSub) (orig : Fin nSub → Fin nPools) (nP : ℕ)
  (pcs : Fin nP → Sr2hpPcG E nSub Fr.F.nOut)

theorem sr2hrn_outer_iff (P : Fin E.x.n × Fin nSub) (b : Fin Fr.F.nOut) :
    Fr.outer P = b ↔ sr2hrdOuter E Fr.F P = b.val := Fin.ext_iff

/-- **The plan's bin size is `sr2hrdBinSize`.** -/
theorem sr2hrn_size (b : Fin (sr2hpxGeo Fr sub orig nP pcs).nOuter) :
    ((sr2hpxGeo Fr sub orig nP pcs).qList b).length + Fr.F.nRow + Fr.F.nMid +
        (sr2hpxGeo Fr sub orig nP pcs).totalL b + ((sr2hpxGeo Fr sub orig nP pcs).donors b).length =
      sr2hrdBinSize E sub Fr.F b.val := by
  unfold sr2hrdBinSize
  have h1 : ((sr2hpxGeo Fr sub orig nP pcs).qList b).length =
      ((univ : Finset (Fin E.R × Fin nSub)).filter fun q =>
        sr2hrdOuter E Fr.F (E.readBlk q.1, q.2) = b.val).card := by
    unfold Sr2hpGeo.qList
    rw [sr2hrn_fm_len (fun r s => (sr2hpxGeo Fr sub orig nP pcs).outerOf (E.readBlk r, s) = b)]
    congr 1
    apply Finset.filter_congr
    intro q _
    exact sr2hrn_outer_iff Fr _ b
  have h2 : (sr2hpxGeo Fr sub orig nP pcs).totalL b =
      ∑ v : Fin E.x.n, ∑ j : Fin E.x.n,
        if sr2hrdOuter E Fr.F (v, sub j) = b.val then
          ((rootInstOfListInst E.x E.w).L v j).card else 0 := by
    unfold Sr2hpGeo.totalL Sr2hpGeo.binInst
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [srBinRestrictInst]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd ((sr2hrn_outer_iff Fr (v, sub j) b).1 h₁) h₂
    · exact absurd ((sr2hrn_outer_iff Fr (v, sub j) b).2 h₂) h₁
    · rfl
  have h3 : ((sr2hpxGeo Fr sub orig nP pcs).donors b).length =
      ((univ : Finset (Fin E.x.n × Fin E.x.n)).filter fun c =>
        ((rootInstOfListInst E.x E.w).L c.1 c.2).Nonempty ∧
          sr2hrdOuter E Fr.F (c.1, sub c.2) = b.val).card := by
    unfold Sr2hpGeo.donors
    rw [sr2hrn_fm_len (fun v j => ((sr2hpxGeo Fr sub orig nP pcs).binInst b).L v j |>.Nonempty)]
    congr 1
    apply Finset.filter_congr
    rintro ⟨v, j⟩ -
    simp only [Sr2hpGeo.binInst, srBinRestrictInst]
    split_ifs with h₁
    · exact ⟨fun hL => ⟨hL, (sr2hrn_outer_iff Fr (v, sub j) b).1 h₁⟩, fun hL => hL.1⟩
    · exact ⟨fun hL => absurd hL Finset.not_nonempty_empty,
        fun hL => absurd ((sr2hrn_outer_iff Fr (v, sub j) b).2 hL.2) h₁⟩
  rw [h1, h2, h3]


end Size

/-! ## 3. The bin scale -/

theorem sr2hrn_pow_mono {a k₀ k : ℕ} (h : k₀ ≤ k) : (a + 1) ^ k₀ ≤ (a + 1) ^ k :=
  Nat.pow_le_pow_right (Nat.succ_pos _) h

/-- Points (`sr2hrnn_pts_le`), rows and middles (`FrameOK` and the entry dims, `sr2hrnn_row_le`,
`sr2hrnn_mid_le`, `sr2hrnn_ent_exp_le`) each contribute at most `2^{⌊…⌋}`. -/
theorem sr2hrn_binPt {M : ℕ} (hM : 1 ≤ M) {k N0 kThreshNum : ℕ} (hk : 2 ≤ k)
    {planNeed : List ℕ → Need} {E : Sr2PlanEnv} (hOk : Sr2PlanEnv.Ok N0 kThreshNum planNeed E)
    (hL : 100 * M ≤ Nat.log2 E.x.n) {nPools : ℕ} (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
    (orig : Fin S.nSub → Fin nPools) (hC : Sr2hrbCtx M E p S orig)
    (b : Fin (S.geo orig S.Fr.ξ).nOuter) :
    ((S.geo orig S.Fr.ξ).qList b).length + S.Fr.F.nRow + S.Fr.F.nMid +
        (S.geo orig S.Fr.ξ).totalL b + ((S.geo orig S.Fr.ξ).donors b).length ≤
      (Nat.log2 E.x.n + 1) ^ k *
        srExpSizeExact E.x.n (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) := by
  obtain ⟨hS, hG, -⟩ := id hC
  have hF : S.Fr.F = (sr2hrdDat M E S.sub S.srk S.hn S.φ).frame S.sub := hS.frame
  obtain ⟨ks, hks, -, -, -, hhi⟩ := hS.ent
  have hent : S.Fr.F.ent = sr2hbRootEnt M ks := by rw [hF]; exact hks
  have ht : S.Fr.F.t = S.dat.t := by rw [hF]; rfl
  have hsz := sr2hrn_size { S.Fr with ξ := S.Fr.ξ } S.sub orig S.nPieces S.pieces b
  have hC' : ∀ s : Fin S.nSub, ((univ : Finset (Fin E.x.n)).filter fun j => S.sub j = s).card ≤
      E.x.n := fun s => (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hle := sr2hrnm_size_le E S.sub S.Fr.F (sr2hrnm_reads_inj E hOk) hC' b.val
  have hpts := sr2hrnn_pts_le hM E hL S.sub S.srk S.hn S.φ b.val
  rw [← hF] at hpts
  have hfr := hG.hframe b
  have hR : S.Fr.F.nRow ≤ (incMixDims S.Fr.F.ent.1 S.Fr.F.ent.2).AC ^ S.Fr.F.t *
      (incMixDims S.Fr.F.ent.1 S.Fr.F.ent.2).CU ^ S.Fr.F.t := hfr.2.2.2.1
  have hMd : S.Fr.F.nMid ≤ (incMixDims S.Fr.F.ent.1 S.Fr.F.ent.2).AB ^ S.Fr.F.t *
      (incMixDims S.Fr.F.ent.1 S.Fr.F.ent.2).ABU ^ S.Fr.F.t := hfr.2.2.1
  rw [hent, ht] at hR hMd
  have hexp := sr2hrnn_ent_exp_le hM hL hhi
  have hR' := hR.trans ((sr2hrnn_row_le M S.dat.t ks).trans (Nat.pow_le_pow_right two_pos hexp))
  have hM' := hMd.trans ((sr2hrnn_mid_le M S.dat.t ks).trans (Nat.pow_le_pow_right two_pos hexp))
  have h4 : 4 ≤ (Nat.log2 E.x.n + 1) ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (Nat.log2 E.x.n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hk
  unfold srExpSizeExact at hpts ⊢
  set X := 2 ^ srDyadicExpExact (Nat.log2 E.x.n) (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92)
  have h3 : 4 * X ≤ (Nat.log2 E.x.n + 1) ^ k * X := Nat.mul_le_mul_right _ h4
  have e : ((S.geo orig S.Fr.ξ).qList b).length + S.Fr.F.nRow + S.Fr.F.nMid +
      (S.geo orig S.Fr.ξ).totalL b + ((S.geo orig S.Fr.ξ).donors b).length =
      sr2hrdBinSize E S.sub S.Fr.F b.val := hsz
  clear hsz
  rw [Nat.mul_comm (sr2hrnmPb E S.Fr.F b.val) E.x.n] at hle
  rw [e]
  omega

/-- **`Sr2hrdOutTh` holds**: the Burnside mean of test 3 (`sr2hrno_root_mean`), using
`17^{dX} ≤ 16^{mF}` (`sr2hrnq_h16`, `bw ≥ 600`). -/
theorem sr2hrn_outTh : Sr2hrdOutTh := by
  intro M hM
  refine ⟨0, fun N0 kThreshNum planNeed E _ _ _ nSub sub srk _ => ?_⟩
  have hbw : 600 ≤ sr2hrtBw M := by have := sr2hrt_bw_add M; omega
  have hm := sr2hrno_root_mean M E sub srk (sr2hrnq_h16 M E.x.n hbw)
  have : ((sr2hrdMean (sr2hrdOut M E sub srk) : ℚ) : ℝ) ≤ ((sr2hrdTh3 M E nSub : ℚ) : ℝ) := by
    unfold sr2hrdTh3
    push_cast
    calc _ ≤ _ := hm
      _ = _ := by ring
  exact_mod_cast this

/-- **`Sr2hrnOutMean` holds**: `7·θ₃ ≤ 2^E` by the θ₃ numerics (`sr2hrnq_theta`). -/
theorem sr2hrn_outMean : Sr2hrnOutMean := by
  intro M hM
  refine ⟨0, 2 ^ (10 ^ 98 * M),
    fun k _ N0 kThreshNum planNeed E hN _ hOk nSub sub _ hSB => ?_⟩
  have hL : 10 ^ 98 * M ≤ Nat.log2 E.x.n := by
    have h2n : 2 ^ (10 ^ 98 * M) ≤ E.x.n := hN.trans hOk.hN0
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) h2n
  have ht := (sr2hrnq_theta hM hL hSB).1
  have h32 := (sr2hrnq_theta hM hL hSB).2
  have hk : (1 : ℚ) ≤ ((Nat.log2 E.x.n + 1) ^ k : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hX0 : (0 : ℚ) ≤ (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℚ) := by
    positivity
  unfold sr2hrdTh3
  push_cast at hk ⊢
  have := mul_le_mul_of_nonneg_right hk hX0
  linarith

theorem sr2hrn_binScale (hO : Sr2hrnOutMean) (hSC : Sr2hrnSubCtx) : Sr2hrbBinScale := by
  intro M hM
  obtain ⟨k1, N1, h1⟩ := hO M hM
  refine ⟨max 2 k1, max N1 (2 ^ (100 * M)),
    fun k hk N0 kThreshNum planNeed E hN hN0 hOk nPools p S orig Ad hC => ?_⟩
  obtain ⟨hS, hG, hT⟩ := id hC
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : k1 ≤ k := le_trans (le_max_right _ _) hk
  have hP : Sr2hrmPool E S.sub := hS.hpool
  have hO' := h1 k1 le_rfl N0 kThreshNum planNeed E (le_trans (le_max_left _ _) hN) hN0 hOk
    S.nSub S.sub hP (hSC M E nPools p S orig hC)
  have hL : 100 * M ≤ Nat.log2 E.x.n := by
    have h2n : 2 ^ (100 * M) ≤ E.x.n := (le_max_right _ _).trans (hN.trans hOk.hN0)
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) h2n
  have hF : S.Fr.F = (sr2hrdDat M E S.sub S.srk S.hn S.φ).frame S.sub := hS.frame
  -- test 3 at the selected digits
  have hOut : ((S.Fr.F.nOut : ℕ) : ℚ) ≤ 7 * sr2hrdTh3 M E S.nSub := by
    have := sr2hrd_tb_out hT
    unfold sr2hrdOut at this
    rw [dif_pos S.hn, ← hF] at this
    exact this
  refine ⟨?_, fun b => ?_⟩
  · show S.Fr.F.nOut ≤ _
    have : ((S.Fr.F.nOut : ℕ) : ℚ) ≤ (((Nat.log2 E.x.n + 1) ^ k1 *
        srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℕ) : ℚ) := hOut.trans hO'
    have h' : S.Fr.F.nOut ≤ (Nat.log2 E.x.n + 1) ^ k1 *
        srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by exact_mod_cast this
    exact h'.trans (Nat.mul_le_mul_right _ (sr2hrn_pow_mono hk1))
  · obtain ⟨ks, hks, hl, hkk, hlo, hhi⟩ := hS.ent
    have hent : S.Fr.F.ent = S.dat.ent := by rw [hF]; rfl
    have ht : S.Fr.F.t = S.dat.t := by rw [hF]; rfl
    refine ⟨⟨ks, ?_, hl, hkk, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show S.Fr.F.ent = _; rw [hent, hks]
    · show _ ≤ M * (S.Fr.F.t * ks.sum); rw [ht]; exact hlo
    · show 10 ^ 92 * (M * (S.Fr.F.t * ks.sum)) ≤ _; rw [ht]; exact hhi
    · rw [← hOk.hq]; exact hOk.hwinHi
    · show S.Fr.Bd ≤ _
      exact hS.hBd.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hk2))
    · exact (hG.hframe b).2.2.1
    · show ((S.geo orig S.Fr.ξ).qList b).length + S.Fr.F.nRow + S.Fr.F.nMid +
          (S.geo orig S.Fr.ξ).totalL b + ((S.geo orig S.Fr.ξ).donors b).length ≤ _
      exact sr2hrn_binPt (le_trans (by norm_num) hM) hk2 hOk hL p S orig hC b

/-- **`Sr2hrnSubCtx` holds**: it is the Sel4 clause `OK.hnSub`. -/
theorem sr2hrn_subCtx : Sr2hrnSubCtx := fun _ _ _ _ _ _ hC => hC.1.hnSub

theorem sr2hrn_binScale_done : Sr2hrbBinScale := sr2hrn_binScale sr2hrn_outMean sr2hrn_subCtx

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
# W16(a) affine kind RAM, wFrame item (f): the header table `HD` (`ModSr2LayAffineKindRamFrHdH`)

Prefix `sr2lakrfh`. The FrX fill `sr2lakrfhEHd` (env `[n, OUT, PB, PCX, i]`, `n = 10`, the context
record `PCX` of FrPhG and the `GD` table) writes

    HD = [BC, AB, AC, ACU, ABU, CU, nOut·ACU^t, nRP·CU^t, nMP·ABU^t, ACU·ABU·CU]

(`sr2lakrfhHdL`; the six dims of `incMixDims ent`, then `F.nBin`, `F.nRow`, `F.nMid`,
`F.Φ.length`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- Selection by the entry index (level `4`): `es[i − k]`. -/
def sr2lakrfhSel (k : ℕ) : List Sr2lnkrexE → Sr2lnkrexE
  | [] => c 0
  | e :: es => eq (v 4) (c k) e (sr2lakrfhSel (k + 1) es)

/-- The branches of the header. -/
def sr2lakrfhHdEs : List Sr2lnkrexE :=
  [sr2lakrfhERowP 0 5 6 14, sr2lakrfhERowP 1 5 6 14, sr2lakrfhERowP 2 5 6 14,
    v 11, v 12, v 13, mul (v 8) (red .prod (v 7) (c 1) (v 11)),
    mul (v 9) (red .prod (v 7) (c 1) (v 13)), mul (v 10) (red .prod (v 7) (c 1) (v 12)),
    mul (mul (v 11) (v 12)) (v 13)]

/-- The header expression (levels `5 G, 6 GD, 7 t, 8 nOut, 9 nRP, 10 nMP, 11 ACU, 12 ABU,
13 CU`). -/
def sr2lakrfhEHd : Sr2lnkrexE :=
  lett (sr2lakrfgP 0) <| lett (sr2lakrfgP 3) <| lett (sr2lakrfgP 4) <| lett (sr2lakrfgP 5) <|
  lett (sr2lakrfgP 6) <| lett (sr2lakrfgP 7) <|
  lett (sr2lakrfhERowP 3 5 6 11) <| lett (sr2lakrfhERowP 4 5 6 12) <|
  lett (sr2lakrfhERowP 5 5 6 13) <|
  sr2lakrfhSel 0 sr2lakrfhHdEs

/-- The header values. -/
def sr2lakrfhHdL (ent : List IncFactor × ℕ) (t nO nR nM : ℕ) : List ℕ :=
  [(sr2lakrfhDimL ent 0).prod, (sr2lakrfhDimL ent 1).prod, (sr2lakrfhDimL ent 2).prod,
    (sr2lakrfhDimL ent 3).prod, (sr2lakrfhDimL ent 4).prod, (sr2lakrfhDimL ent 5).prod,
    nO * (sr2lakrfhDimL ent 3).prod ^ t, nR * (sr2lakrfhDimL ent 5).prod ^ t,
    nM * (sr2lakrfhDimL ent 4).prod ^ t,
    (sr2lakrfhDimL ent 3).prod * (sr2lakrfhDimL ent 4).prod * (sr2lakrfhDimL ent 5).prod]

/-- Time of one header entry. -/
def sr2lakrfhTh (G t : ℕ) : ℕ := 2500 + 800 * G + 65 * t

theorem sr2lakrfh_dimL_pos (ent : List IncFactor × ℕ) (X : ℕ) :
    ∀ x ∈ sr2lakrfhDimL ent X, 1 ≤ x := by
  intro x hx
  simp only [sr2lakrfhDimL, List.mem_map] at hx
  obtain ⟨f, -, rfl⟩ := hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lnkf_dims1_pos ent.2 f
  rcases X with _ | _ | _ | _ | _ | _ | X <;>
    simp only [sr2lakrfhX, incDimsPow] <;> apply Nat.one_le_pow <;> assumption

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **Selection.** -/
theorem sr2lakrfh_sel {env : List ℕ} {i val T : ℕ} (h4 : 4 < env.length) (hi : env.getD 4 0 = i)
    (hiW : (i : ℤ) ≤ W) :
    ∀ (es : List Sr2lnkrexE) (k : ℕ), k ≤ i → i < k + es.length →
      (∀ j < es.length, j + k = i → Sr2lnkrexG W S PB D ν (es.getD j (c 0)) env val T) →
      Sr2lnkrexG W S PB D ν (sr2lakrfhSel k es) env val (T + 40 * es.length)
  | [], k, h1, h2, _ => absurd h2 (by simp; omega)
  | e :: es, k, h1, h2, hb => by
      have Gi := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 4) h4 hi hiW
      have Gk := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
        (n := k) (le_trans (by exact_mod_cast h1) hiW)
      have H := Sr2lnkrexG.eq (p := e) (q := sr2lakrfhSel (k + 1) es) (vp := val) (vq := val)
        (tp := T) (tq := T + 40 * es.length) Gi Gk
        (fun he => by have := hb 0 (by simp) (by omega); simpa using this)
        (fun hne => sr2lakrfh_sel h4 hi hiW es (k + 1) (by omega) (by simp at h2; omega)
          (fun j hj hji => by
            have := hb (j + 1) (by simp; omega) (by omega)
            simpa using this))
      rw [ite_self] at H
      refine H.mono ?_
      simp only [List.length_cons]
      omega

set_option maxHeartbeats 8000000 in
/-- **The header entry `i`.** -/
theorem sr2lakrfh_eHd (ent : List IncFactor × ℕ) {n OUT PCX G GDp t nO nR nM i Y : ℕ}
    (hC0 : ν (PCX + 0) = (G : ℤ)) (hC3 : ν (PCX + 3) = (GDp : ℤ)) (hC4 : ν (PCX + 4) = (t : ℤ))
    (hC5 : ν (PCX + 5) = (nO : ℤ)) (hC6 : ν (PCX + 6) = (nR : ℤ)) (hC7 : ν (PCX + 7) = (nM : ℤ))
    (hCP : PCX + 8 ≤ PB) (hG : (sr2lnkfUs ent).length = G)
    (hgd : ∀ X < 6, ∀ g < G, ν (GDp + X * G + g) = ((sr2lakrfhDimL ent X).getD g 1 : ℤ))
    (hGDP : GDp + 6 * G ≤ PB) (hPS : PB ≤ S) (hi : i < 10)
    (hY : (∀ X < 6, (sr2lakrfhDimL ent X).prod ≤ Y) ∧ (sr2lakrfhDimL ent 3).prod ^ t ≤ Y ∧
      (sr2lakrfhDimL ent 4).prod ^ t ≤ Y ∧ (sr2lakrfhDimL ent 5).prod ^ t ≤ Y ∧
      (∀ x ∈ sr2lakrfhHdL ent t nO nR nM, x ≤ Y) ∧ t + 1 ≤ Y ∧ nO ≤ Y ∧ nR ≤ Y ∧ nM ≤ Y)
    (hW : ((S + 2 * Y + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakrfhEHd [n, OUT, PB, PCX, i]
      ((sr2lakrfhHdL ent t nO nR nM).getD i 0) (sr2lakrfhTh G t) := by
  obtain ⟨hXY, hpA, hpB, hpC, hL, htY, hnO, hnR, hnM⟩ := hY
  have hWn : ∀ x : ℕ, x ≤ S + 2 * Y + 2 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hlen : ∀ X, (sr2lakrfhDimL ent X).length = G := fun X => by rw [sr2lakrfh_dimL_len, hG]
  have hpos := sr2lakrfh_dimL_pos ent
  have hGS : G ≤ S := by omega
  have G1 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i] 0 G (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC0 (by omega) hW
  have G2 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G] 3 GDp (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC3 (by omega) hW
  have G3 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GDp] 4 t (CTX := PCX) (B := S + 2 * Y + 2) (by simp) (by simp)
    (by omega) hPS hC4 (by omega) hW
  have G4 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GDp, t] 5 nO (CTX := PCX) (B := S + 2 * Y + 2) (by simp)
    (by simp) (by omega) hPS hC5 (by omega) hW
  have G5 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GDp, t, nO] 6 nR (CTX := PCX) (B := S + 2 * Y + 2) (by simp)
    (by simp) (by omega) hPS hC6 (by omega) hW
  have G6 := sr2lakrfg_gp (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    [n, OUT, PB, PCX, i, G, GDp, t, nO, nR] 7 nM (CTX := PCX) (B := S + 2 * Y + 2) (by simp)
    (by simp) (by omega) hPS hC7 (by omega) hW
  have rowp : ∀ (env : List ℕ) (X ℓ : ℕ), X < 6 → env.length = ℓ → 6 < env.length →
      env.getD 5 0 = G → env.getD 6 0 = GDp →
      Sr2lnkrexG W S PB D ν (sr2lakrfhERowP X 5 6 ℓ) env
        (sr2lakrfhDimL ent X).prod (55 + 180 * G) := fun env X ℓ hX hℓ h6 h5 h6' =>
    sr2lakrfh_rowp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (X := X)
      (lG := 5) (lGD := 6) (G := G) (GDp := GDp) (Bd := S + 2 * Y + 2)
      (l := sr2lakrfhDimL ent X) hℓ ⟨by omega, by omega⟩ h5 h6' (hlen X) (hpos X)
      (hgd X hX) (by nlinarith) hPS (by have := hXY X hX; omega) hW
  have P1 := rowp [n, OUT, PB, PCX, i, G, GDp, t, nO, nR, nM] 3 11 (by omega) (by simp)
    (by simp) (by simp) (by simp)
  have P2 := rowp [n, OUT, PB, PCX, i, G, GDp, t, nO, nR, nM, (sr2lakrfhDimL ent 3).prod] 4 12
    (by omega) (by simp) (by simp) (by simp) (by simp)
  have P3 := rowp [n, OUT, PB, PCX, i, G, GDp, t, nO, nR, nM, (sr2lakrfhDimL ent 3).prod,
    (sr2lakrfhDimL ent 4).prod] 5 13 (by omega) (by simp) (by simp) (by simp) (by simp)
  have hA1 : 1 ≤ (sr2lakrfhDimL ent 3).prod := sr2lakrfh_list_pos _ (hpos 3)
  have hB1 : 1 ≤ (sr2lakrfhDimL ent 4).prod := sr2lakrfh_list_pos _ (hpos 4)
  have hC1 : 1 ≤ (sr2lakrfhDimL ent 5).prod := sr2lakrfh_list_pos _ (hpos 5)
  have hAY := hXY 3 (by omega)
  have hBY := hXY 4 (by omega)
  have hCY := hXY 5 (by omega)
  have hmem : ∀ j < 10, (sr2lakrfhHdL ent t nO nR nM).getD j 0 ≤ Y := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by simp [sr2lakrfhHdL]; omega)]
    exact hL _ (List.getElem_mem _)
  have S1 := sr2lakrfh_sel (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, PCX, i, G, GDp, t, nO, nR, nM, (sr2lakrfhDimL ent 3).prod,
      (sr2lakrfhDimL ent 4).prod, (sr2lakrfhDimL ent 5).prod])
    (i := i) (val := (sr2lakrfhHdL ent t nO nR nM).getD i 0) (T := 100 + 180 * G + 65 * t)
    (by simp) (by simp) (hWn i (by omega)) sr2lakrfhHdEs 0 (by omega)
    (by simp [sr2lakrfhHdEs]; omega)
    (fun j hj hji => by
      simp only [Nat.add_zero] at hji
      subst hji
      have hv := hmem j (by simpa [sr2lakrfhHdEs] using hj)
      simp only [sr2lakrfhHdEs, List.length_cons, List.length_nil] at hj
      have pw : ∀ (lb b : ℕ), 11 ≤ lb → lb < 14 →
          [n, OUT, PB, PCX, j, G, GDp, t, nO, nR, nM, (sr2lakrfhDimL ent 3).prod,
            (sr2lakrfhDimL ent 4).prod, (sr2lakrfhDimL ent 5).prod].getD lb 0 = b → 1 ≤ b →
          b ^ t ≤ Y →
          Sr2lnkrexG W S PB D ν (red .prod (v 7) (c 1) (v lb))
            [n, OUT, PB, PCX, j, G, GDp, t, nO, nR, nM, (sr2lakrfhDimL ent 3).prod,
              (sr2lakrfhDimL ent 4).prod, (sr2lakrfhDimL ent 5).prod] (b ^ t) (55 + t * 65) :=
        fun lb b _ hlb hb hb1 hbt => sr2lakrfh_powv (lm := 7) (lb := lb) (by simp)
          (by simp) (by simp; omega) hb hb1 (by omega) (by omega) hW
      interval_cases j
      · exact (rowp _ 0 14 (by omega) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
      · exact (rowp _ 1 14 (by omega) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
      · exact (rowp _ 2 14 (by omega) (by simp) (by simp) (by simp) (by simp)).mono (by omega)
      · exact (Sr2lnkrexG.vat (k := 11) (y := (sr2lakrfhDimL ent 3).prod) (by simp) (by simp)
          (hWn _ (by omega))).mono (by omega)
      · exact (Sr2lnkrexG.vat (k := 12) (y := (sr2lakrfhDimL ent 4).prod) (by simp) (by simp)
          (hWn _ (by omega))).mono (by omega)
      · exact (Sr2lnkrexG.vat (k := 13) (y := (sr2lakrfhDimL ent 5).prod) (by simp) (by simp)
          (hWn _ (by omega))).mono (by omega)
      · exact (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 8) (y := nO) (by simp) (by simp)
          (hWn _ (by omega))) (pw 11 _ (by omega) (by omega) (by simp) hA1 hpA)
          (hWn _ (by simp [sr2lakrfhHdL] at hv; omega))).mono (by omega)
      · exact (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 9) (y := nR) (by simp) (by simp)
          (hWn _ (by omega))) (pw 13 _ (by omega) (by omega) (by simp) hC1 hpC)
          (hWn _ (by simp [sr2lakrfhHdL] at hv; omega))).mono (by omega)
      · exact (Sr2lnkrexG.mul (Sr2lnkrexG.vat (k := 10) (y := nM) (by simp) (by simp)
          (hWn _ (by omega))) (pw 12 _ (by omega) (by omega) (by simp) hB1 hpB)
          (hWn _ (by simp [sr2lakrfhHdL] at hv; omega))).mono (by omega)
      · have hAB : (sr2lakrfhDimL ent 3).prod * (sr2lakrfhDimL ent 4).prod ≤
            (sr2lakrfhDimL ent 3).prod * (sr2lakrfhDimL ent 4).prod * (sr2lakrfhDimL ent 5).prod :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact (Sr2lnkrexG.mul (Sr2lnkrexG.mul
          (Sr2lnkrexG.vat (k := 11) (y := (sr2lakrfhDimL ent 3).prod) (by simp) (by simp)
            (hWn _ (by omega)))
          (Sr2lnkrexG.vat (k := 12) (y := (sr2lakrfhDimL ent 4).prod) (by simp) (by simp)
            (hWn _ (by omega))) (hWn _ (by simp [sr2lakrfhHdL] at hv; omega)))
          (Sr2lnkrexG.vat (k := 13) (y := (sr2lakrfhDimL ent 5).prod) (by simp) (by simp)
            (hWn _ (by omega))) (hWn _ (by simp [sr2lakrfhHdL] at hv; omega))).mono (by omega))
  have H := Sr2lnkrexG.lett G1 (Sr2lnkrexG.lett G2 (Sr2lnkrexG.lett G3 (Sr2lnkrexG.lett G4
    (Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett P1 (Sr2lnkrexG.lett P2
      (Sr2lnkrexG.lett P3 S1))))))))
  refine H.mono ?_
  unfold sr2lakrfhTh
  simp only [sr2lakrfhHdEs, List.length_cons, List.length_nil]
  omega

end G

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
# W16(a) affine kind RAM, wFrame item (f): the header fill (`ModSr2LayAffineKindRamFrHdM`)

Prefix `sr2lakrfh`. `sr2lakrfh_hd_meets`: the FrX fill with `sr2lakrfhEHd` writes the ten-word
header `HD` for `F := sr2lakfFrame ent t loc D π`:

* `HD[X] = sr2lakrfhX X (incMixDims ent.1 ent.2)` for `X < 6` (`BC, AB, AC, ACU, ABU, CU`),
* `HD[6] = F.nBin`, `HD[7] = F.nRow`, `HD[8] = F.nMid`, `HD[9] = F.Φ.length`.

It reads `PCX` (`+0 G`, `+3 GDp`, `+4 t`, `+5 nOut`, `+6 nRP`, `+7 nMP`) and `GD`.
Time `sr2lakrfxT 10 (sr2lakrfhTh G t)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

set_option maxHeartbeats 8000000 in
/-- **The header fill.** -/
theorem sr2lakrfh_hd_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d Dp : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog sr2lakrfhEHd))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 5 + sr2lnkrexDep sr2lakrfhEHd ≤ Dp)
    {μ : ℕ → ℤ} {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
    {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP} {PCX G GDp HD PB Y : ℕ}
    (hG : (sr2lnkfUs ent).length = G)
    (hC0 : μ (PCX + 0) = (G : ℤ)) (hC3 : μ (PCX + 3) = (GDp : ℤ)) (hC4 : μ (PCX + 4) = (t : ℤ))
    (hC5 : μ (PCX + 5) = (D.nOut : ℤ)) (hC6 : μ (PCX + 6) = (D.nRP : ℤ))
    (hC7 : μ (PCX + 7) = (D.nMP : ℤ))
    (hgd : ∀ X < 6, ∀ g < G, μ (GDp + X * G + g) = ((sr2lakrfhDimL ent X).getD g 1 : ℤ))
    (hl1 : PCX + 8 ≤ HD ∨ HD + 10 ≤ PCX) (hl2 : GDp + 6 * G ≤ HD ∨ HD + 10 ≤ GDp)
    (hCP : PCX + 8 ≤ PB) (hGDP : GDp + 6 * G ≤ PB) (hOP : HD + 10 ≤ PB)
    (hsp : PB + Dp ≤ lim.space)
    (hY : (∀ X < 6, (sr2lakrfhDimL ent X).prod ≤ Y) ∧ (sr2lakrfhDimL ent 3).prod ^ t ≤ Y ∧
      (sr2lakrfhDimL ent 4).prod ^ t ≤ Y ∧ (sr2lakrfhDimL ent 5).prod ^ t ≤ Y ∧
      (∀ x ∈ sr2lakrfhHdL ent t D.nOut D.nRP D.nMP, x ≤ Y) ∧ t + 1 ≤ Y ∧ D.nOut ≤ Y ∧
      D.nRP ≤ Y ∧ D.nMP ≤ Y)
    (hW2 : ((lim.space + 2 * Y + 2 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hCTX : (PCX : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [((10 : ℕ) : ℤ), (HD : ℤ), (PB : ℤ), (PCX : ℤ)] μ
      (sr2lakrfxT 10 (sr2lakrfhTh G t))
      (fun _ μ' => (∀ X < 6, μ' (HD + X) = (sr2lakrfhX X (incMixDims ent.1 ent.2) : ℤ)) ∧
        μ' (HD + 6) = ((sr2lakfFrame ent t loc D π).nBin : ℤ) ∧
        μ' (HD + 7) = ((sr2lakfFrame ent t loc D π).nRow : ℤ) ∧
        μ' (HD + 8) = ((sr2lakfFrame ent t loc D π).nMid : ℤ) ∧
        μ' (HD + 9) = ((sr2lakfFrame ent t loc D π).Φ.length : ℤ) ∧
        ∀ a < PB, (a < HD ∨ HD + 10 ≤ a) → μ' a = μ a) := by
  have H := sr2lakrfx_meets (lim := lim) (P := P) (p := p) (d := d) (μ := μ)
    (f := fun i => (sr2lakrfhHdL ent t D.nOut D.nRP D.nMP).getD i 0)
    (n := 10) (OUT := HD) (PB := PB) (CTX := PCX) (D := Dp)
    (tE := sr2lakrfhTh G t) hp hE hdiv hpow hlog hOP hD hsp hsw hCTX hd
    (fun i hi ν hν => by
      have ag : ∀ a, a < PB → (a < HD ∨ HD + 10 ≤ a) → ν a = μ a := hν
      refine sr2lakrfh_eHd (W := lim.word) (S := lim.space) (PB := PB) (D := Dp) (ν := ν) ent
        (n := 10) (OUT := HD) (Y := Y)
        (by rw [ag _ (by omega) (by omega)]; exact hC0)
        (by rw [ag _ (by omega) (by omega)]; exact hC3)
        (by rw [ag _ (by omega) (by omega)]; exact hC4)
        (by rw [ag _ (by omega) (by omega)]; exact hC5)
        (by rw [ag _ (by omega) (by omega)]; exact hC6)
        (by rw [ag _ (by omega) (by omega)]; exact hC7) hCP hG
        (fun X hX g hg => by
          rw [ag _ (by nlinarith) (by
            rcases hl2 with h | h
            · left; nlinarith
            · right; omega)]
          exact hgd X hX g hg)
        hGDP (by omega) hi hY hW2)
  have hΦ : (sr2lakfFrame ent t loc D π).Φ.length =
      (sr2lakrfhDimL ent 3).prod * (sr2lakrfhDimL ent 4).prod * (sr2lakrfhDimL ent 5).prod := by
    show (sr2itPhi (sr2lnkfUs ent) loc.tabs).length = _
    rw [sr2itPhi_length, sr2lakrfh_dimL_A, sr2lakrfh_dimL_B, sr2lakrfh_dimL_C]; rfl
  refine H.mono le_rfl fun _ μ' h => ⟨fun X hX => ?_, ?_, ?_, ?_, ?_, h.2⟩
  · rw [h.1 X (by omega), sr2lakrfh_mix]
    interval_cases X <;> rfl
  · rw [h.1 6 (by omega)]
    show _ = ((D.nOut * (sr2lnkfA ent).prod ^ t : ℕ) : ℤ)
    rw [← sr2lakrfh_dimL_A]; rfl
  · rw [h.1 7 (by omega)]
    show _ = ((D.nRP * (sr2lnkfC ent).prod ^ t : ℕ) : ℤ)
    rw [← sr2lakrfh_dimL_C]; rfl
  · rw [h.1 8 (by omega)]
    show _ = ((D.nMP * (sr2lnkfB ent).prod ^ t : ℕ) : ℤ)
    rw [← sr2lakrfh_dimL_B]; rfl
  · rw [h.1 9 (by omega), hΦ]; rfl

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
# W16(a) affine kind RAM, wFrame item (g), stage P: Φ, header and tables (`ModSr2LayAffineKindRamFrTopP`)

Prefix `sr2lakrft`. One procedure `sr2lakrftPBody x`, args
`[PCX, G, GRC, KK, t, O, TA, numR, nP, numJ, GD]`, generic in `(ent, t, loc, D, π)`
(`F := sr2lakfFrame ent t loc D π`). It writes the PCX record (`+0 G, +1 GRC, +2 KK, +3 GD,
+4 t, +5..7` the point-data counts read at `O..O+2`), then the partner's fills (all from
a822a0c1b1e450801): `GD` (6G), `HD = GD + 6G` (10), `PHI = HD + 10` (`|Φ|`, read back from
`HD + 9`), `PCL = PHI + |Φ|`, `BIN = PCL + nPt`, `ROW = BIN + nPt`, `MID = ROW + nPt` (`nDn`
cells), with `nPt = numR·nP`, `nDn = numR·numJ`. The point data are the OUTER/RPRE/MPRE tables
at `O` (`sr2lakptOUTER/RPRE/MPRE`), the digit tables are `ACU = TA`, `CU = TA + n1`,
`ABU = TA + 2·n1` (`n1 = nPt·(t·G)`, stride `t·G`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The PCX record writer, args `[PCX, G, GRC, KK, GD, t, nO, nR, nM]`. -/
def sr2lakrftPcxBody : Stmt :=
  .store (v 0) (v 1) ;; .store (v 0 +' k 1) (v 2) ;; .store (v 0 +' k 2) (v 3) ;;
  .store (v 0 +' k 3) (v 4) ;; .store (v 0 +' k 4) (v 5) ;; .store (v 0 +' k 5) (v 6) ;;
  .store (v 0 +' k 6) (v 7) ;; .store (v 0 +' k 7) (v 8) ;; .set 0 (k 0)

set_option maxHeartbeats 4000000 in
theorem sr2lakrftPcx_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakrftPcxBody) {μ : ℕ → ℤ} {PCX G GRC KK GD t nO nR nM : ℕ}
    (hsp : PCX + 8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PCX : ℤ), (G : ℤ), (GRC : ℤ), (KK : ℤ), (GD : ℤ), (t : ℤ), (nO : ℤ),
        (nR : ℤ), (nM : ℤ)] μ 100
      (fun _ μ' => μ' (PCX + 0) = (G : ℤ) ∧ μ' (PCX + 1) = (GRC : ℤ) ∧
        μ' (PCX + 2) = (KK : ℤ) ∧ μ' (PCX + 3) = (GD : ℤ) ∧ μ' (PCX + 4) = (t : ℤ) ∧
        μ' (PCX + 5) = (nO : ℤ) ∧ μ' (PCX + 6) = (nR : ℤ) ∧ μ' (PCX + 7) = (nM : ℤ) ∧
        ∀ a, (a < PCX ∨ PCX + 8 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftPcxBody
  ram_light_begin
  ram_light_store PCX (G : ℤ)
  ram_light_store (PCX + 1) (GRC : ℤ)
  ram_light_store (PCX + 2) (KK : ℤ)
  ram_light_store (PCX + 3) (GD : ℤ)
  ram_light_store (PCX + 4) (t : ℤ)
  ram_light_store (PCX + 5) (nO : ℤ)
  ram_light_store (PCX + 6) (nR : ℤ)
  ram_light_store (PCX + 7) (nM : ℤ)
  ram_light_set 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals first
    | (simp (disch := ram_ne) only [Nat.add_zero, Function.update_of_ne, Function.update_self]; done)
    | skip
  ram_time? []

/-- Procedure indices of stage P. -/
structure Sr2lakrftPIx where
  iPcx : ℕ
  xGd : ℕ
  eGd : ℕ
  xHd : ℕ
  eHd : ℕ
  xPhi : ℕ
  ePhi : ℕ
  xPcl : ℕ
  ePcl : ℕ
  iT : ℕ
  iH : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

/-- The program holds stage P's procedures. -/
structure Sr2lakrftPProg (P : Program) (x : Sr2lakrftPIx) (TD : List ℕ) (NC : ℕ)
    (Rs : List Sr2IncRec) (Ab : List ℕ) : Prop where
  pcx : P[x.iPcx]? = some sr2lakrftPcxBody
  xGd : P[x.xGd]? = some (sr2lakrfxBody x.eGd)
  eGd : P[x.eGd]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakrfhEGd TD NC))
  xHd : P[x.xHd]? = some (sr2lakrfxBody x.eHd)
  eHd : P[x.eHd]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2lakrfhEHd)
  xPhi : P[x.xPhi]? = some (sr2lakrfxBody x.ePhi)
  ePhi : P[x.ePhi]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2lakrfhEPhi Rs Ab))
  xPcl : P[x.xPcl]? = some (sr2lakrfxBody x.ePcl)
  ePcl : P[x.ePcl]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (Sr2lnkrexE.v 4))
  iT : P[x.iT]? = some (sr2lkrftBody x.iH)
  iH : P[x.iH]? = some sr2lkrfhBody
  div : P[x.iDiv]? = some srDivNatBody
  pow : P[x.iPow]? = some paPow2Body
  log : P[x.iLog]? = some srLog2Body

/-- Stage P. Locals: `0..10` args, `11 nPt, 12 nDn, 13 tG, 14 n1, 15 6G, 16 HD, 17 PHI,
18 nO, 19 nR, 20 nM, 21 10, 22 |Φ|, 23 PCL, 24 BIN, 25 ROW, 26 MID, 27 OUTER, 28 RPRE,
29 MPRE, 30 radix, 31 digit table, 32`. -/
def sr2lakrftPBody (x : Sr2lakrftPIx) : Stmt :=
  .set 11 (v 7 *' v 8) ;; .set 12 (v 7 *' v 9) ;; .set 13 (v 4 *' v 1) ;;
  .set 14 (v 11 *' v 13) ;; .set 15 (k 6 *' v 1) ;; .set 16 (v 10 +' v 15) ;;
  .set 17 (v 16 +' k 10) ;; .set 18 (.load (v 5)) ;; .set 19 (.load (v 5 +' k 1)) ;;
  .set 20 (.load (v 5 +' k 2)) ;; .set 21 (k 10) ;;
  .call x.iPcx [v 0, v 1, v 2, v 3, v 10, v 4, v 18, v 19, v 20] 32 ;;
  .call x.xGd [v 15, v 10, v 16, v 0] 32 ;;
  .call x.xHd [v 21, v 16, v 17, v 0] 32 ;;
  .set 22 (.load (v 16 +' k 9)) ;; .set 23 (v 17 +' v 22) ;;
  .call x.xPhi [v 22, v 17, v 23, v 0] 32 ;;
  .set 24 (v 23 +' v 11) ;;
  .call x.xPcl [v 11, v 23, v 24, v 0] 32 ;;
  .set 25 (v 24 +' v 11) ;; .set 26 (v 25 +' v 11) ;; .set 27 (v 5 +' k 3) ;;
  .set 28 (v 27 +' v 11) ;; .set 29 (v 28 +' v 11) ;; .set 30 (v 10 +' k 3 *' v 1) ;;
  .call x.iT [v 11, v 27, v 6, v 4, v 1, v 30, v 24] 32 ;;
  .set 30 (v 10 +' k 5 *' v 1) ;; .set 31 (v 6 +' v 14) ;;
  .call x.iT [v 11, v 28, v 31, v 4, v 1, v 30, v 25] 32 ;;
  .set 30 (v 10 +' k 4 *' v 1) ;; .set 31 (v 31 +' v 14) ;;
  .call x.iT [v 12, v 29, v 31, v 4, v 1, v 30, v 26] 32 ;;
  .set 0 (k 0)

/-- Time of stage P. -/
def sr2lakrftPT (Rs : List Sr2IncRec) (Ab : List ℕ) (lTD G t nPt nDn nΦ Y K : ℕ) : ℕ :=
  sr2lakrfxT (6 * G) (sr2lakrfhGdT lTD K) + sr2lakrfxT 10 (sr2lakrfhTh G t) +
    sr2lakrfxT nΦ (sr2lakrfhTp Rs Ab Y K G) + sr2lakrfxT nPt 15 + 2 * sr2lkrftT nPt t G +
    sr2lkrftT nDn t G + 500

/-- The end of stage P's tables (`GD` at `GD`). -/
def sr2lakrftPEnd (GD G nΦ nPt nDn : ℕ) : ℕ := GD + 6 * G + 10 + nΦ + 3 * nPt + nDn

/-- The word bounds of stage P (data bound `Y`, copy bound `K`). -/
structure Sr2lakrftPW (lim : Limits) (ent : List IncFactor × ℕ) (t : ℕ) (loc : Sr2lakLoc)
    {numR numJ nP : ℕ} (D : Sr2lakPts numR numJ nP) (π : Fin numJ → Fin nP)
    (TD : List ℕ) (NC : ℕ) (Rs : List Sr2IncRec) (Ab : List ℕ) (grc : ℕ → ℕ) (Y K : ℕ) : Prop where
  w1 : ((lim.space + 7 * Y + 2 : ℕ) : ℤ) ≤ lim.word
  w2 : ((sr2lakrfhBw Rs Ab Y : ℕ) : ℤ) ≤ lim.word
  sw : (lim.space : ℤ) ≤ lim.word
  GY : (sr2lnkfUs ent).length ≤ Y
  rc : ∀ g < (sr2lnkfUs ent).length, grc g ≤ Y
  kk : ∀ g < (sr2lnkfUs ent).length, loc.kk g ≤ K
  KY : K + 1 ≤ Y
  NC : NC ≤ Y
  TDb : ∀ x ∈ TD, x ≤ Y
  TDl : TD.length ≤ Y
  DY : ∀ g < (sr2lnkfUs ent).length, ∀ X < 6, (sr2lakrfhDimL ent X).getD g 1 ≤ Y
  hd : (∀ X < 6, (sr2lakrfhDimL ent X).prod ≤ Y) ∧ (sr2lakrfhDimL ent 3).prod ^ t ≤ Y ∧
      (sr2lakrfhDimL ent 4).prod ^ t ≤ Y ∧ (sr2lakrfhDimL ent 5).prod ^ t ≤ Y ∧
      (∀ x ∈ sr2lakrfhHdL ent t D.nOut D.nRP D.nMP, x ≤ Y) ∧ t + 1 ≤ Y ∧ D.nOut ≤ Y ∧
      D.nRP ≤ Y ∧ D.nMP ≤ Y
  phi : (sr2lakfFrame ent t loc D π).Φ.length ≤ Y
  bin : ((sr2lakfFrame ent t loc D π).nBin : ℤ) ≤ lim.word
  row : ((sr2lakfFrame ent t loc D π).nRow : ℤ) ≤ lim.word
  mid : ((sr2lakfFrame ent t loc D π).nMid : ℤ) ≤ lim.word

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **Stage P meets** its contract. -/
theorem sr2lakrftP_meets {lim : Limits} {P : Program} {p d Dp : ℕ} {x : Sr2lakrftPIx}
    {TD : List ℕ} {NC : ℕ} {Rs : List Sr2IncRec} {Ab : List ℕ}
    (hp : P[p]? = some (sr2lakrftPBody x)) (hP : Sr2lakrftPProg P x TD NC Rs Ab)
    (hDg : 5 + sr2lnkrexDep (sr2lakrfhEGd TD NC) ≤ Dp) (hDh : 5 + sr2lnkrexDep sr2lakrfhEHd ≤ Dp)
    (hDp : 5 + sr2lnkrexDep (sr2lakrfhEPhi Rs Ab) ≤ Dp) (hD6 : 6 ≤ Dp)
    {μ : ℕ → ℤ} {ent : List IncFactor × ℕ} {t : ℕ} {loc : Sr2lakLoc} {numR numJ nP : ℕ}
    {D : Sr2lakPts numR numJ nP} {π : Fin numJ → Fin nP} {grc : ℕ → ℕ}
    {PCX G GRCp KKp O TA GD Y K : ℕ}
    (hG : (sr2lnkfUs ent).length = G) (hok : Sr2lakLocOK ent loc)
    (hloc : ∀ g < G, ∃ h : grc g < Rs.length, loc.R g = Rs[grc g] ∧
      loc.abu g = Ab.getD (grc g) 0)
    (hTD : ∀ g < G, ∀ X < 6, TD.getD (X * NC + grc g) 0 ^ loc.kk g = (sr2lakrfhDimL ent X).getD g 1)
    (hW : Sr2lakrftPW lim ent t loc D π TD NC Rs Ab grc Y K)
    (hGR : ∀ g < G, μ (GRCp + g) = (grc g : ℤ)) (hKK : ∀ g < G, μ (KKp + g) = (loc.kk g : ℤ))
    (hnO : μ O = (D.nOut : ℤ)) (hnR : μ (O + 1) = (D.nRP : ℤ)) (hnM : μ (O + 2) = (D.nMP : ℤ))
    (hout : ∀ (v : Fin numR) (a : Fin nP), μ (sr2lakptOUTER O + v.val * nP + a.val) = (D.outer (v, a) : ℤ))
    (hrpre : ∀ (v : Fin numR) (a : Fin nP),
      μ (sr2lakptRPRE O numR nP + v.val * nP + a.val) = (D.rpre (v, a) : ℤ))
    (hmpre : ∀ (v : Fin numR) (j : Fin numJ),
      μ (sr2lakptMPRE O numR nP + v.val * numJ + j.val) = (D.mpre v j : ℤ))
    (hacu : ∀ (v : Fin numR) (a : Fin nP), ∀ c < t * G,
      μ (TA + (v.val * nP + a.val) * (t * G) + c) = (sr2lakfAcu loc D ent (v, a) (c / G) (c % G) : ℤ))
    (hcu : ∀ (v : Fin numR) (a : Fin nP), ∀ c < t * G,
      μ (TA + numR * nP * (t * G) + (v.val * nP + a.val) * (t * G) + c) =
        (sr2lakfCu loc D ent (v, a) (c / G) (c % G) : ℤ))
    (habu : ∀ (v : Fin numR) (j : Fin numJ), ∀ c < t * G,
      μ (TA + 2 * (numR * nP * (t * G)) + (v.val * numJ + j.val) * (t * G) + c) =
        (sr2lakfAbu loc D π ent v j (c / G) (c % G) : ℤ))
    (hPG : PCX + 8 ≤ GRCp) (hPK : PCX + 8 ≤ KKp) (hPO : PCX + 8 ≤ O) (hPT : PCX + 8 ≤ TA)
    (hGRG : GRCp + G ≤ GD) (hKKG : KKp + G ≤ GD)
    (hOG : O + 3 + 2 * (numR * nP) + numR * numJ ≤ GD)
    (hTG : TA + 2 * (numR * nP * (t * G)) + numR * numJ * (t * G) ≤ GD)
    (hsp : sr2lakrftPEnd GD G (sr2lakfFrame ent t loc D π).Φ.length (numR * nP) (numR * numJ) +
      Dp ≤ lim.space) (ht : t ≤ lim.space) (htG : t * G ≤ lim.space) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(PCX : ℤ), (G : ℤ), (GRCp : ℤ), (KKp : ℤ), (t : ℤ), (O : ℤ), (TA : ℤ),
        (numR : ℤ), (nP : ℤ), (numJ : ℤ), (GD : ℤ)] μ
      (sr2lakrftPT Rs Ab TD.length G t (numR * nP) (numR * numJ)
        (sr2lakfFrame ent t loc D π).Φ.length Y K)
      (fun res μ' => res = 0 ∧
        (∀ X < 6, μ' (GD + 6 * G + X) = (sr2lakrfhX X (incMixDims ent.1 ent.2) : ℤ)) ∧
        μ' (GD + 6 * G + 6) = ((sr2lakfFrame ent t loc D π).nBin : ℤ) ∧
        μ' (GD + 6 * G + 7) = ((sr2lakfFrame ent t loc D π).nRow : ℤ) ∧
        μ' (GD + 6 * G + 8) = ((sr2lakfFrame ent t loc D π).nMid : ℤ) ∧
        μ' (GD + 6 * G + 9) = ((sr2lakfFrame ent t loc D π).Φ.length : ℤ) ∧
        Seg μ' (GD + 6 * G + 10) (sr2lakfFrame ent t loc D π).Φ ∧
        (∀ (v : Fin numR) (a : Fin nP),
          μ' (GD + 6 * G + 10 + (sr2lakfFrame ent t loc D π).Φ.length + v.val * nP + a.val) =
            (((sr2lakfFrame ent t loc D π).cls (v, a)).val : ℤ)) ∧
        (∀ (v : Fin numR) (a : Fin nP),
          μ' (GD + 6 * G + 10 + (sr2lakfFrame ent t loc D π).Φ.length + numR * nP +
              v.val * nP + a.val) = (((sr2lakfFrame ent t loc D π).bin (v, a)).val : ℤ)) ∧
        (∀ (v : Fin numR) (a : Fin nP),
          μ' (GD + 6 * G + 10 + (sr2lakfFrame ent t loc D π).Φ.length + 2 * (numR * nP) +
              v.val * nP + a.val) = (((sr2lakfFrame ent t loc D π).row (v, a)).val : ℤ)) ∧
        (∀ (v : Fin numR) (j : Fin numJ),
          μ' (GD + 6 * G + 10 + (sr2lakfFrame ent t loc D π).Φ.length + 3 * (numR * nP) +
              v.val * numJ + j.val) = (((sr2lakfFrame ent t loc D π).mid v j).val : ℤ)) ∧
        ∀ a, (a < PCX ∨ (PCX + 8 ≤ a ∧ a < GD)) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftPBody sr2lakrftPT
  unfold sr2lakrftPEnd at hsp
  obtain ⟨nΦ, hnΦ⟩ : ∃ m, (sr2lakfFrame ent t loc D π).Φ.length = m := ⟨_, rfl⟩
  obtain ⟨nPt, hnPt⟩ : ∃ m, numR * nP = m := ⟨_, rfl⟩
  obtain ⟨nDn, hnDn⟩ : ∃ m, numR * numJ = m := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ m, nPt * (t * G) = m := ⟨_, rfl⟩
  rw [hnΦ] at hsp ⊢
  rw [hnPt] at hsp hOG hTG hcu habu ⊢
  rw [hnDn] at hsp hOG hTG ⊢
  have hsw := hW.sw
  have hspw : (lim.space : ℕ) ≤ lim.space := le_rfl
  have hPw : (PCX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show PCX ≤ lim.space by omega)) hsw
  have hGn1 : (nPt : ℤ) * ((t : ℤ) * (G : ℤ)) = (n1 : ℤ) := by rw [← hn1]; push_cast; ring
  have e1 : (numR : ℤ) * (nP : ℤ) = (nPt : ℤ) := by rw [← hnPt]; push_cast; ring
  have e2 : (numR : ℤ) * (numJ : ℤ) = (nDn : ℤ) := by rw [← hnDn]; push_cast; ring
  ram_light_begin
  ram_light_set ((nPt : ℕ) : ℤ) using e1
  ram_light_set ((nDn : ℕ) : ℤ) using e2
  ram_light_set ((t * G : ℕ) : ℤ)
  ram_light_set ((n1 : ℕ) : ℤ) using hGn1
  ram_light_set ((6 * G : ℕ) : ℤ)
  ram_light_set ((GD + 6 * G : ℕ) : ℤ)
  ram_light_set ((GD + 6 * G + 10 : ℕ) : ℤ)
  have l0 : μ ((O : ℤ).toNat) = (D.nOut : ℤ) := by rw [Int.toNat_natCast]; exact hnO
  have l1 : μ (((O : ℤ) + 1).toNat) = (D.nRP : ℤ) := by
    rw [show ((O : ℤ) + 1).toNat = O + 1 by omega]; exact hnR
  have l2 : μ (((O : ℤ) + 2).toNat) = (D.nMP : ℤ) := by
    rw [show ((O : ℤ) + 2).toNat = O + 2 by omega]; exact hnM
  ram_light_set (D.nOut : ℤ) using l0
  ram_light_set (D.nRP : ℤ) using l1
  ram_light_set (D.nMP : ℤ) using l2
  ram_light_set ((10 : ℕ) : ℤ)
  -- PCX record
  ram_light_call (sr2lakrftPcx_meets (lim := lim) (d := d + 1) (μ := μ) (PCX := PCX) (G := G)
    (GRC := GRCp) (KK := KKp) (GD := GD) (t := t) (nO := D.nOut) (nR := D.nRP) (nM := D.nMP)
    hP.pcx (by omega) hsw) with r0 μ0 ⟨c0, c1, c2, c3, c4, c5, c6, c7, k0⟩
  have q0 : ∀ a, PCX + 8 ≤ a → μ0 a = μ a := fun a ha => k0 a (Or.inr ha)
  -- GD
  ram_light_call (sr2lakrfh_gd_meets (lim := lim) (d := d + 1) (D := Dp) TD NC hP.xGd hP.eGd hP.div
    hP.pow hP.log hDg (μ := μ0) (ent := ent) (G := G) (GDp := GD) (PB := GD + 6 * G)
    (PCX := PCX) (GRCp := GRCp) (KKp := KKp) (Y := Y) (K := K) (grc := grc) (kk := loc.kk)
    hG c0 c1 c2 (fun g hg => by rw [q0 _ (by omega)]; exact hGR g hg)
    (fun g hg => by rw [q0 _ (by omega)]; exact hKK g hg) (by omega) hGRG hKKG le_rfl
    (by omega) hsw (by omega) hW.w1 (by have := hW.GY; omega) (fun g hg => hW.rc g (by omega))
    (fun g hg => hW.kk g (by omega)) (by have := hW.KY; omega) hW.NC hW.TDb hW.TDl hTD
    (fun g hg => hW.DY g (by omega))) with r1 μ1 ⟨g1, k1⟩
  have q1 : ∀ a, a < GD → μ1 a = μ0 a := fun a ha => k1 a (by omega) (Or.inl ha)
  -- HD
  ram_light_call (sr2lakrfh_hd_meets (lim := lim) (d := d + 1) (Dp := Dp) hP.xHd hP.eHd hP.div
    hP.pow hP.log hDh (μ := μ1) (ent := ent) (t := t) (loc := loc) (D := D) (π := π)
    (PCX := PCX) (G := G) (GDp := GD) (HD := GD + 6 * G) (PB := GD + 6 * G + 10) (Y := Y) hG
    (by rw [q1 _ (by omega)]; exact c0) (by rw [q1 _ (by omega)]; exact c3)
    (by rw [q1 _ (by omega)]; exact c4) (by rw [q1 _ (by omega)]; exact c5)
    (by rw [q1 _ (by omega)]; exact c6) (by rw [q1 _ (by omega)]; exact c7)
    (fun X hX g hg => g1 X hX g hg)
    (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) le_rfl (by omega) hW.hd
    (by have := hW.w1; push_cast at this ⊢; omega) hsw hPw
    (by omega)) with r2 μ2 ⟨h0, h6, h7, h8, h9, k2⟩
  have q2 : ∀ a, a < GD + 6 * G → μ2 a = μ1 a := fun a ha => k2 a (by omega) (Or.inl ha)
  have l9 : μ2 (((GD : ℤ) + 6 * (G : ℤ) + 9).toNat) = (nΦ : ℤ) := by
    rw [show ((GD : ℤ) + 6 * (G : ℤ) + 9).toNat = GD + 6 * G + 9 by omega, h9, hnΦ]
  ram_light_set (nΦ : ℤ) using l9
  ram_light_set ((GD + 6 * G + 10 + nΦ : ℕ) : ℤ)
  -- Φ
  have hP2 : ∀ a, a < GD → μ2 a = μ0 a := fun a ha => by rw [q2 _ (by omega), q1 _ ha]
  have hphi := sr2lakrfh_phi_meets (lim := lim) (d := d + 1) (Dp := Dp) Rs Ab hP.xPhi hP.ePhi
    hP.div hP.pow hP.log hDp (μ := μ2) (ent := ent) (t := t) (loc := loc) (D := D) (π := π)
    (PCX := PCX) (G := G) (GRCp := GRCp) (KKp := KKp) (GDp := GD) (PHI := GD + 6 * G + 10)
    (PB := GD + 6 * G + 10 + nΦ) (Y := Y) (K := K) (grc := grc) hG hok hloc
    (by rw [hP2 _ (by omega)]; exact c0) (by rw [hP2 _ (by omega)]; exact c1)
    (by rw [hP2 _ (by omega)]; exact c2) (by rw [hP2 _ (by omega)]; exact c3)
    (fun g hg => by rw [hP2 _ (by omega), q0 _ (by omega)]; exact hGR g hg)
    (fun g hg => by rw [hP2 _ (by omega), q0 _ (by omega)]; exact hKK g hg)
    (fun X hX g hg => by
      have : X * G + g < 6 * G := by nlinarith
      rw [q2 _ (by omega)]; exact g1 X hX g hg)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (by omega) (by omega) (by omega) (by omega) (by rw [hnΦ]) (by omega)
    (fun g hg => hW.kk g (by omega)) (fun g hg => hW.rc g (by omega)) hW.phi hW.KY hW.w2
    (by have := hW.w1; push_cast at this ⊢; omega) hsw hPw (by omega)
  rw [hnΦ] at hphi
  ram_light_call hphi with r3 μ3 ⟨p3, k3⟩
  have q3 : ∀ a, a < GD + 6 * G + 10 → μ3 a = μ2 a := fun a ha => k3 a (by omega) (Or.inl ha)
  ram_light_set ((GD + 6 * G + 10 + nΦ + nPt : ℕ) : ℤ)
  -- PCL
  have hpcl := sr2lakrfh_pcl_meets (lim := lim) (d := d + 1) (μ := μ3) (ent := ent) (t := t)
    (loc := loc) (D := D) (π := π) (numR := numR) (nP := nP)
    (PCL := GD + 6 * G + 10 + nΦ) (PB := GD + 6 * G + 10 + nΦ + nPt) (PCX := PCX)
    hP.xPcl hP.ePcl hP.div hP.pow hP.log hD6 (by rw [hnPt]) (by omega) hsw hPw (by omega)
  rw [hnPt] at hpcl
  ram_light_call hpcl with r4 μ4 ⟨p4, k4⟩
  have q4 : ∀ a, a < GD + 6 * G + 10 + nΦ → μ4 a = μ3 a := fun a ha =>
    k4 a (by omega) (Or.inl ha)
  have q40 : ∀ a, a < GD → μ4 a = μ0 a := fun a ha => by
    rw [q4 _ (by omega), q3 _ (by omega), hP2 _ ha]
  ram_light_set ((GD + 6 * G + 10 + nΦ + nPt + nPt : ℕ) : ℤ)
  ram_light_set ((GD + 6 * G + 10 + nΦ + nPt + nPt + nPt : ℕ) : ℤ)
  ram_light_set ((O + 3 : ℕ) : ℤ)
  ram_light_set ((O + 3 + nPt : ℕ) : ℤ)
  ram_light_set ((O + 3 + nPt + nPt : ℕ) : ℤ)
  ram_light_set ((GD + 3 * G : ℕ) : ℤ)
  -- BIN
  have hbin := sr2lakrfh_bin_meets (lim := lim) (d := d + 1) (μ := μ4) (ent := ent) (t := t)
    (loc := loc) (D := D) (π := π) (OUTER := O + 3) (ACU := TA) (GDp := GD) (G := G)
    (BIN := GD + 6 * G + 10 + nΦ + nPt) hP.iT hP.iH hG
    (fun v a => by
      have := sr2lkrfw_idx v a
      simp only [hnPt, hnDn] at this
      rw [q40 _ (by omega), q0 _ (by omega)]; exact hout v a)
    (fun v a c hc => by
      have := sr2lakrft_idx2 v.isLt a.isLt hc
      simp only [hnPt, hnDn] at this
      rw [q40 _ (by omega), q0 _ (by omega)]; exact hacu v a c hc)
    (fun g hg => by rw [q4 _ (by omega), q3 _ (by omega), q2 _ (by omega)]; exact g1 3 (by omega) g hg)
    (by rw [hnPt, hn1]; omega) (by omega) (by rw [hnPt]; omega) (by rw [hnPt]; omega) ht hsw
    (by omega) hW.bin (Or.inl (by rw [hnPt, hn1]; omega)) (Or.inl (by omega))
    (Or.inl (by rw [hnPt]; omega))
  rw [hnPt] at hbin
  ram_light_call hbin with r5 μ5 ⟨p5, k5⟩
  ram_light_set ((GD + 5 * G : ℕ) : ℤ)
  ram_light_set ((TA + n1 : ℕ) : ℤ)
  have q50 : ∀ a, a < GD → μ5 a = μ0 a := fun a ha => by rw [k5 _ (Or.inl (by omega)), q40 _ ha]
  -- ROW
  have hrow := sr2lakrfh_row_meets (lim := lim) (d := d + 1) (μ := μ5) (ent := ent) (t := t)
    (loc := loc) (D := D) (π := π) (RPRE := O + 3 + nPt) (CUD := TA + n1) (GDp := GD) (G := G)
    (ROW := GD + 6 * G + 10 + nΦ + nPt + nPt) hP.iT hP.iH hG
    (fun v a => by
      have := sr2lkrfw_idx v a
      simp only [hnPt, hnDn] at this
      rw [q50 _ (by omega), q0 _ (by omega)]
      have e := hrpre v a; unfold sr2lakptRPRE at e; rw [hnPt] at e; exact e)
    (fun v a c hc => by
      have := sr2lakrft_idx2 v.isLt a.isLt hc
      simp only [hnPt, hnDn] at this
      rw [q50 _ (by omega), q0 _ (by omega)]
      have e := hcu v a c hc; rw [hn1] at e; exact e)
    (fun g hg => by
      rw [k5 _ (Or.inl (by omega)), q4 _ (by omega), q3 _ (by omega), q2 _ (by omega)]
      exact g1 5 (by omega) g hg)
    (by rw [hnPt, hn1]; omega) (by omega) (by rw [hnPt]; omega) (by rw [hnPt]; omega) ht hsw
    (by omega) hW.row (Or.inl (by rw [hnPt, hn1]; omega)) (Or.inl (by omega))
    (Or.inl (by rw [hnPt]; omega))
  rw [hnPt] at hrow
  ram_light_call hrow with r6 μ6 ⟨p6, k6⟩
  ram_light_set ((GD + 4 * G : ℕ) : ℤ)
  ram_light_set ((TA + n1 + n1 : ℕ) : ℤ)
  have q60 : ∀ a, a < GD → μ6 a = μ0 a := fun a ha => by rw [k6 _ (Or.inl (by omega)), q50 _ ha]
  -- MID
  have hmid := sr2lakrfh_mid_meets (lim := lim) (d := d + 1) (μ := μ6) (ent := ent) (t := t)
    (loc := loc) (D := D) (π := π) (MPRE := O + 3 + nPt + nPt) (ABD := TA + n1 + n1) (GDp := GD)
    (G := G) (MID := GD + 6 * G + 10 + nΦ + nPt + nPt + nPt) hP.iT hP.iH hG
    (fun v j => by
      have := sr2lkrfw_idx v j
      simp only [hnPt, hnDn] at this
      rw [q60 _ (by omega), q0 _ (by omega)]
      have e := hmpre v j; unfold sr2lakptMPRE at e; rw [hnPt] at e
      rw [show O + 3 + nPt + nPt = O + 3 + 2 * nPt by omega]; exact e)
    (fun v j c hc => by
      have := sr2lakrft_idx2 v.isLt j.isLt hc
      simp only [hnPt, hnDn] at this
      rw [q60 _ (by omega), q0 _ (by omega)]
      have e := habu v j c hc; rw [hn1] at e
      rw [show TA + n1 + n1 = TA + 2 * n1 by omega]; exact e)
    (fun g hg => by
      rw [k6 _ (Or.inl (by omega)), k5 _ (Or.inl (by omega)), q4 _ (by omega), q3 _ (by omega),
        q2 _ (by omega)]
      exact g1 4 (by omega) g hg)
    (by rw [hnDn]; omega) (by omega) (by rw [hnDn]; omega) (by rw [hnDn]; omega) ht hsw
    (by omega) hW.mid (Or.inl (by rw [hnDn]; omega)) (Or.inl (by omega))
    (Or.inl (by rw [hnDn]; omega))
  rw [hnDn] at hmid
  ram_light_call hmid with r7 μ7 ⟨p7, k7⟩
  ram_light_set 0
  have c7 : ∀ a, a < GD + 6 * G + 10 + nΦ → μ7 a = μ3 a := fun a ha => by
    rw [k7 a (Or.inl (by omega)), k6 a (Or.inl (by omega)), k5 a (Or.inl (by omega)),
      k4 a (by omega) (Or.inl ha)]
  have d7 : ∀ a, a < GD + 6 * G + 10 → μ7 a = μ2 a := fun a ha => by
    rw [c7 a (by omega), q3 a ha]
  have e7 : ∀ a, GD + 6 * G + 10 + nΦ ≤ a → a < GD + 6 * G + 10 + nΦ + nPt → μ7 a = μ4 a :=
    fun a ha hb => by rw [k7 a (Or.inl (by omega)), k6 a (Or.inl (by omega)), k5 a (Or.inl (by omega))]
  have f7 : ∀ a, GD + 6 * G + 10 + nΦ + nPt ≤ a → a < GD + 6 * G + 10 + nΦ + nPt + nPt →
      μ7 a = μ5 a := fun a ha hb => by rw [k7 a (Or.inl (by omega)), k6 a (Or.inl (by omega))]
  have g7 : ∀ a, GD + 6 * G + 10 + nΦ + nPt + nPt ≤ a →
      a < GD + 6 * G + 10 + nΦ + nPt + nPt + nPt → μ7 a = μ6 a :=
    fun a ha hb => by rw [k7 a (Or.inl (by omega))]
  show (0 : ℤ) = 0 ∧ _
  simp only [hnΦ, hnPt, hnDn]
  refine ⟨trivial, fun X hX => ?_, ?_, ?_, ?_, ?_, ?_, fun v a => ?_, fun v a => ?_, fun v a => ?_,
    fun v j => ?_, fun a ha => ?_⟩
  · rw [d7 _ (by omega)]; exact h0 X hX
  · rw [d7 _ (by omega)]; exact h6
  · rw [d7 _ (by omega)]; exact h7
  · rw [d7 _ (by omega)]; exact h8
  · rw [d7 _ (by omega), h9, hnΦ]
  · refine p3.congr (fun i hi => ?_)
    rw [c7 _ (by omega)]
  · have := sr2lkrfw_idx v a
    simp only [hnPt] at this
    rw [e7 _ (by omega) (by omega)]; exact p4 v a
  · have := sr2lkrfw_idx v a
    simp only [hnPt] at this
    rw [show GD + 6 * G + 10 + nΦ + nPt + v.val * nP + a.val =
      GD + 6 * G + 10 + nΦ + nPt + v.val * nP + a.val from rfl]
    rw [f7 _ (by omega) (by omega)]; exact p5 v a
  · have := sr2lkrfw_idx v a
    simp only [hnPt] at this
    rw [show GD + 6 * G + 10 + nΦ + 2 * nPt + v.val * nP + a.val =
      GD + 6 * G + 10 + nΦ + nPt + nPt + v.val * nP + a.val by omega]
    rw [g7 _ (by omega) (by omega)]; exact p6 v a
  · have := sr2lkrfw_idx v j
    simp only [hnDn] at this
    rw [show GD + 6 * G + 10 + nΦ + 3 * nPt + v.val * numJ + j.val =
      GD + 6 * G + 10 + nΦ + nPt + nPt + nPt + v.val * numJ + j.val by omega]
    exact p7 v j
  · have h40 : μ7 a = μ0 a := by
      rw [k7 a (Or.inl (by omega)), k6 a (Or.inl (by omega)), k5 a (Or.inl (by omega))]
      rcases ha with h1 | ⟨h1, h2⟩ <;> exact q40 a (by omega)
    rw [h40]
    rcases ha with h1 | ⟨h1, h2⟩
    · exact k0 a (Or.inl h1)
    · exact q0 a h1
  ram_time? []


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
# W16(a) affine kind RAM, wFrame item (g), top part B (`ModSr2LayAffineKindRamFrTopB`)

Prefix `sr2lakrft`. The procedure `sr2lakrftBBody x`, args `[numR, nP, numJ, t, ie, OUT, SC]`:
reads the record of part A at `SC` (`[G, O, TA, GD, GRC, KK]`), runs stage P (Φ, header, tables),
the frame writer `sr2lkrfw` at `OUT`, and copies the six dims from `HD` to `END .. END+5`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of part B. -/
structure Sr2lakrftBIx where
  iP : ℕ
  px : Sr2lakrftPIx
  iW : ℕ
  iC : ℕ

/-- Part B. Locals: `0..6` args, `7 G, 8 O, 9 TA, 10 GD, 11 GRC, 12 KK, 13 PCX, 14, 15 HD, 16 PHI,
17 nBin, 18 nRow, 19 nMid, 20 nΦ, 21 nOut, 22 nPt, 23, 24 PCL, 25 BIN, 26 ROW, 27 MID, 28 END`. -/
def sr2lakrftBBody (x : Sr2lakrftBIx) : Stmt :=
  .set 7 (.load (v 6)) ;; .set 8 (.load (v 6 +' k 1)) ;; .set 9 (.load (v 6 +' k 2)) ;;
  .set 10 (.load (v 6 +' k 3)) ;; .set 11 (.load (v 6 +' k 4)) ;; .set 12 (.load (v 6 +' k 5)) ;;
  .set 13 (v 6 +' k 17) ;;
  .call x.iP [v 13, v 7, v 11, v 12, v 3, v 8, v 9, v 0, v 1, v 2, v 10] 14 ;;
  .set 15 (v 10 +' k 6 *' v 7) ;; .set 16 (v 15 +' k 10) ;;
  .set 17 (.load (v 15 +' k 6)) ;; .set 18 (.load (v 15 +' k 7)) ;; .set 19 (.load (v 15 +' k 8)) ;;
  .set 20 (.load (v 15 +' k 9)) ;; .set 21 (.load (v 8)) ;;
  .set 22 (v 0 *' v 1) ;;
  .set 24 (v 16 +' v 20) ;; .set 25 (v 24 +' v 22) ;; .set 26 (v 25 +' v 22) ;;
  .set 27 (v 26 +' v 22) ;;
  .call x.iW [v 4, v 3, v 17, v 18, v 19, v 22, v 21, v 0, v 1, v 2, v 25, v 26, v 27, v 24,
    v 16, v 20, v 5] 28 ;;
  .call x.iC [k 6, v 15, v 28] 29 ;;
  .set 0 (v 28)

/-- The affine frame. -/
abbrev sr2lakrftF {lay : Sr2lakLay} (M : ℕ) (φ : Sr2lakDig lay) (numR : ℕ) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) : Sr2lcFrame numR numJ nP :=
  sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π

/-- Time of part B. -/
def sr2lakrftBT (Rs : List Sr2IncRec) (Ab : List ℕ) (lTD G t nPt nDn nΦ Y K : ℕ) : ℕ :=
  sr2lakrftPT Rs Ab lTD G t nPt nDn nΦ Y K + sr2lkrfwT nPt nDn nΦ + 600

/-- The post of part B. -/
def sr2lakrftBPost {lay : Sr2lakLay} (M : ℕ) (φ : Sr2lakDig lay) (numR : ℕ) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (menu : List (List IncFactor × ℕ)) (OUT : ℕ) (μ μ' : ℕ → ℤ)
    (res : ℤ) : Prop :=
  res = (sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length : ℤ) ∧
    Sr2lcFrameLoc μ' OUT (sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length) menu
      (sr2lakrftF M φ numR π) ∧
    (∀ X < 6, μ' (sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length + X) =
      (sr2lakrfhX X (incMixDims (sr2lagEnt lay M φ).1 (sr2lagEnt lay M φ).2) : ℤ)) ∧
    ∀ a < OUT, μ' a = μ a

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **Part B meets** its contract. -/
theorem sr2lakrftB_meets {lim : Limits} {Q : Program} {p d Dp : ℕ} {x : Sr2lakrftBIx}
    {lay : Sr2lakLay} {M SM : ℕ} (hok : Sr2lagLayOK lay M) (φ : Sr2lakDig lay)
    (hSM : ∀ β < lay.nB, sr2lagSeedCode φ β < SM)
    (hp : Q[p]? = some (sr2lakrftBBody x))
    (hPb : Q[x.iP]? = some (sr2lakrftPBody x.px))
    (hPP : Sr2lakrftPProg Q x.px (sr2lakrfhTD lay M SM) (lay.nTy * SM) (sr2lakrfyRsA lay SM)
      (sr2lakrfyAbA lay SM))
    (hW : Q[x.iW]? = some (sr2lkrfwBody x.iC)) (hC : Q[x.iC]? = some sr2lkrfcBody)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) {μ : ℕ → ℤ} {SC OUT ie Y K : ℕ}
    {menu : List (List IncFactor × ℕ)}
    (hmid : Sr2lakrftMid μ M SM φ numR π SC)
    (hDg : 5 + sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD lay M SM) (lay.nTy * SM)) ≤ Dp)
    (hDh : 5 + sr2lnkrexDep sr2lakrfhEHd ≤ Dp)
    (hDp : 5 + sr2lnkrexDep (sr2lakrfhEPhi (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)) ≤ Dp)
    (hD6 : 6 ≤ Dp)
    (hPW : Sr2lakrftPW lim (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π : Sr2lakPts numR numJ nP) π
      (sr2lakrfhTD lay M SM) (lay.nTy * SM) (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)
      (sr2lakrfyGrc φ SM) Y K)
    (hsp : sr2lakrftPEnd (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay)
      (sr2lagGrp φ).length (sr2lakrftF M φ numR π).Φ.length (numR * nP) (numR * numJ) + Dp ≤
        lim.space)
    (ht : lay.t ≤ lim.space) (htG : lay.t * (sr2lagGrp φ).length ≤ lim.space)
    (hd : d + 3 < lim.depth) (hie : menu[ie]? = some (sr2lagEnt lay M φ))
    (hOUT : sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length + 6 ≤ SC) :
    Meets lim Q p d [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (lay.t : ℤ), (ie : ℤ), (OUT : ℤ), (SC : ℤ)] μ
      (sr2lakrftBT (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) (sr2lakrfhTD lay M SM).length
        (sr2lagGrp φ).length lay.t (numR * nP) (numR * numJ) (sr2lakrftF M φ numR π).Φ.length Y K)
      (fun res μ' => sr2lakrftBPost M φ numR π menu OUT μ μ' res) := by
  refine Meets.of_body hp ?_
  unfold sr2lakrftBBody sr2lakrftBT
  have hsw := hPW.sw
  have hseed := hSM
  have hGl := sr2lakrfg_run_G φ hseed
  have hGn : (sr2lagGrp φ).length ≤ lay.nB := by rw [← hGl]; exact sr2lakrfgr_G_le _ _
  have hsp0 := hsp
  unfold sr2lakrftPEnd at hsp
  -- address facts
  have hO1 : SC + 25 + 15 + 6 * lay.nB ≤ sr2lakrftO SC lay := by
    unfold sr2lakrftO sr2lakrftGEnd; omega
  have hO2 : sr2lakrftO SC lay ≤ sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hO3 : sr2lakrftE2 SC numR nP numJ lay + numJ ≤ sr2lakrftTA SC numR nP numJ lay := by
    unfold sr2lakrftTA; omega
  have hO4 : sr2lakrftTA SC numR nP numJ lay ≤
      sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay := by
    unfold sr2lakrftGD; omega
  have hO5 : sr2lakrftO SC lay + 3 + 2 * (numR * nP) + numR * numJ ≤
      sr2lakrftE2 SC numR nP numJ lay := by
    unfold sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd; omega
  have hO6 : sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay ≤ lim.space := by omega
  have rG := hmid.rG
  have rO := hmid.rO
  have rTA := hmid.rTA
  have rGD := hmid.rGD
  have rGRC := hmid.rGRC
  have rKK := hmid.rKK
  have l0 : μ ((SC : ℤ).toNat) = (((sr2lagGrp φ).length : ℕ) : ℤ) := by
    rw [Int.toNat_natCast]; exact hmid.rG
  have l1 : μ (((SC : ℤ) + 1).toNat) = ((sr2lakrftO SC lay : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 1).toNat = SC + 1 by omega]; exact hmid.rO
  have l2 : μ (((SC : ℤ) + 2).toNat) = ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 2).toNat = SC + 2 by omega]; exact hmid.rTA
  have l3 : μ (((SC : ℤ) + 3).toNat) =
      ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 3).toNat = SC + 3 by omega]; exact hmid.rGD
  have l4 : μ (((SC : ℤ) + 4).toNat) = ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 4).toNat = SC + 4 by omega]; exact hmid.rGRC
  have l5 : μ (((SC : ℤ) + 5).toNat) = ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) := by
    rw [show ((SC : ℤ) + 5).toNat = SC + 5 by omega]; exact hmid.rKK
  light_set (((sr2lagGrp φ).length : ℕ) : ℤ) using l0
  light_set ((sr2lakrftO SC lay : ℕ) : ℤ) using l1
  light_set ((sr2lakrftTA SC numR nP numJ lay : ℕ) : ℤ) using l2
  light_set ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay : ℕ) : ℤ) using l3
  light_set ((sr2lakrftGRC (SC + 25) lay.nB : ℕ) : ℤ) using l4
  light_set ((sr2lakrftGKK (SC + 25) lay.nB : ℕ) : ℤ) using l5
  light_set ((SC + 17 : ℕ) : ℤ)
  have hloc : ∀ g < (sr2lagGrp φ).length, ∃ h : sr2lakrfyGrc φ SM g < (sr2lakrfyRsA lay SM).length,
      (sr2lagLoc' lay φ).R g = (sr2lakrfyRsA lay SM)[sr2lakrfyGrc φ SM g] ∧
      (sr2lagLoc' lay φ).abu g = (sr2lakrfyAbA lay SM).getD (sr2lakrfyGrc φ SM g) 0 :=
    fun g hg => by
      obtain ⟨h1, -, -, h4⟩ := sr2lakrfy_tabA hok φ hSM hg
      have hlt := sr2lakrfy_grc_lt hok φ hSM hg
      have hl : sr2lakrfyGrc φ SM g < (sr2lakrfyRsA lay SM).length := by
        simpa [sr2lakrfyRsA] using hlt
      refine ⟨hl, ?_, h4.symm⟩
      rw [← sr2lakrfy_rec_eq hl]; exact h1.symm
  have HP := sr2lakrftP_meets (lim := lim) (P := Q) (p := x.iP) (d := d + 1) (Dp := Dp)
    (x := x.px) hPb hPP hDg hDh hDp hD6 (μ := μ) (ent := sr2lagEnt lay M φ) (t := lay.t)
    (loc := sr2lagLoc' lay φ) (D := sr2lagPts lay φ π) (π := π) (grc := sr2lakrfyGrc φ SM)
    (PCX := SC + 17) (G := (sr2lagGrp φ).length) (GRCp := sr2lakrftGRC (SC + 25) lay.nB)
    (KKp := sr2lakrftGKK (SC + 25) lay.nB) (O := sr2lakrftO SC lay)
    (TA := sr2lakrftTA SC numR nP numJ lay)
    (GD := sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) (Y := Y) (K := K)
    (sr2lag_us_len M φ) (sr2lag_locOK hok φ) hloc
    (fun g hg X hX => sr2lakrfh_td_ok hok φ hSM g (by rw [sr2lag_us_len M φ]; exact hg) X hX)
    hPW hmid.g.grc hmid.g.kk hmid.pt.nOut hmid.pt.nRP hmid.pt.nMP hmid.pt.outer hmid.pt.rpre
    hmid.pt.mpre hmid.acu hmid.cu hmid.abu
    (by unfold sr2lakrftGRC; omega) (by unfold sr2lakrftGKK; omega) (by omega) (by omega)
    (by unfold sr2lakrftGRC; omega) (by unfold sr2lakrftGKK; omega) (by omega)
    (by unfold sr2lakrftGD; omega) hsp0 ht htG (by omega)
  light_call HP with r1 μ1 ⟨rfl, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, k1⟩
  have hnO1 : μ1 (sr2lakrftO SC lay) = ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut : ℤ) := by
    rw [k1 _ (Or.inr ⟨by omega, by omega⟩)]; exact hmid.pt.nOut
  have q6 : μ1 (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℕ) + 6 * (sr2lagGrp φ).length + 6) = ((sr2lakrftF M φ numR π).nBin : ℤ) := p2
  have l15 : ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length : ℕ) : ℤ)) = ((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) := by push_cast; ring
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length : ℕ)) : ℤ)
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 : ℕ)) : ℤ)
  have l17 : μ1 (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 6).toNat = ((sr2lakrftF M φ numR π).nBin : ℤ) := by
    rw [show (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 6).toNat = (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 6 by omega]; exact p2
  have l18 : μ1 (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 7).toNat = ((sr2lakrftF M φ numR π).nRow : ℤ) := by
    rw [show (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 7).toNat = (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 7 by omega]; exact p3
  have l19 : μ1 (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 8).toNat = ((sr2lakrftF M φ numR π).nMid : ℤ) := by
    rw [show (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 8).toNat = (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 8 by omega]; exact p4
  have l20 : μ1 (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 9).toNat = ((sr2lakrftF M φ numR π).Φ.length : ℤ) := by
    rw [show (((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) : ℤ) + 6 * ((sr2lagGrp φ).length : ℤ) + 9).toNat = (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 9 by omega]; exact p5
  have l21 : μ1 ((sr2lakrftO SC lay : ℤ).toNat) =
      ((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut : ℤ) := by
    rw [Int.toNat_natCast]; exact hnO1
  light_set (((sr2lakrftF M φ numR π).nBin : ℕ) : ℤ) using l17
  light_set (((sr2lakrftF M φ numR π).nRow : ℕ) : ℤ) using l18
  light_set (((sr2lakrftF M φ numR π).nMid : ℕ) : ℤ) using l19
  light_set (((sr2lakrftF M φ numR π).Φ.length : ℕ) : ℤ) using l20
  light_set (((sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut : ℕ) : ℤ) using l21
  light_set ((numR : ℤ) * (nP : ℤ))
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length : ℕ)) : ℤ)
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + numR * nP : ℕ)) : ℤ)
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + 2 * (numR * nP) : ℕ)) : ℤ)
  light_set ((((sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + 3 * (numR * nP) : ℕ)) : ℤ)
  have hFt : (sr2lakrftF M φ numR π).t = lay.t := rfl
  have hFnC : (sr2lakrftF M φ numR π).nCls = numR * nP := rfl
  have hFnO : (sr2lakrftF M φ numR π).nOut = (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut := rfl
  have HW := sr2lkrfw_meets (lim := lim) (P := Q) (p := x.iW) (iC := x.iC) (d := d + 1) hW hC
    (μ := μ1) (menu := menu) (F := sr2lakrftF M φ numR π) (ie := ie)
    (BINI := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + numR * nP)
    (ROWI := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + 2 * (numR * nP))
    (MIDI := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length + 3 * (numR * nP))
    (PCLI := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10 + (sr2lakrftF M φ numR π).Φ.length) (PHII := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length + 10) (OUT := OUT)
    hie p8 p9 p7 p10 p6 (by omega) hsw (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by unfold sr2lkrfwEnd at hOUT ⊢; omega)) (Or.inr (by unfold sr2lkrfwEnd at hOUT ⊢; omega))
    (Or.inr (by unfold sr2lkrfwEnd at hOUT ⊢; omega)) (Or.inr (by unfold sr2lkrfwEnd at hOUT ⊢; omega))
    (Or.inr (by unfold sr2lkrfwEnd at hOUT ⊢; omega))
  light_call HW using hFt, hFnC, hFnO with r2 μ2 ⟨rfl, w1, k2⟩
  have hOE : OUT ≤ sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length := by unfold sr2lkrfwEnd; omega
  have hCp := sr2lkrfc_meets (lim := lim) (P := Q) (p := x.iC) (d := d + 1) (μ := μ2) (n := 6)
    (SRC := (sr2lakrftGD SC numR nP numJ (sr2lagGrp φ).length lay) + 6 * (sr2lagGrp φ).length) (DST := (sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length)) hC (by omega) (by omega) hsw (Or.inr (by omega))
  have tq : sr2lkrfcT 6 = 108 := rfl
  light_call hCp using tq with r3 μ3 ⟨c3, k3⟩
  light_set (((sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length) : ℕ) : ℤ)
  show sr2lakrftBPost M φ numR π menu OUT μ μ3 (((sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF M φ numR π).Φ.length : ℕ)) : ℤ)
  unfold sr2lakrftBPost
  refine ⟨rfl, ?_, fun X hX => ?_, fun a ha => ?_⟩
  · intro μ'' hμ''
    refine w1 μ'' (fun a h1 h2 => ?_)
    rw [hμ'' a h1 h2, k3 a (Or.inl (by omega))]
  · rw [c3 X hX]
    rw [k2 _ (Or.inr (by omega))]; exact p1 X hX
  · rw [k3 a (Or.inl (by omega)), k2 a (Or.inl ha), k1 a (Or.inl (by omega))]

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
# W16(a) affine kind RAM, wFrame item (g), the top body (`ModSr2LayAffineKindRamFrTop`)

Prefix `sr2lakrft`. `sr2lakrftTopBody x`, args `[numR, nP, numJ, POOL, FR, LAY, t, ie, OUT, SC]`:
part A (`ModSr2LayAffineKindRamFrTopA`: groups, point data, POOL copy, digit tables), then part B
(`…TopB`: Φ, header, tables, frame writer at `OUT`, dims). Returns `END`.
`sr2lakrftTop_meets`: `Sr2lcFrameLoc μ' OUT END menu F` for the affine frame `F`
(`sr2lakrftF M φ numR π`), the six dims at `END .. END+5`, memory below `OUT` unchanged.
Scratch layout above `SC`: see TopA.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of the top body. -/
structure Sr2lakrftTIx where
  iA : ℕ
  ax : Sr2lakrftAIx
  iB : ℕ
  bx : Sr2lakrftBIx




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
# W16(a) affine kind, piece C sizes: the entry is on the menu (`ModSr2LayAffineKindRecipeSzMenu`)

Prefix `sr2lakzm`. At every digit vector `φ` of the recipe layout `sr2lakLay L n η N es`, the
frame's entry `sr2lagEnt lay (sr2lakM L) φ` lies in `sr2lakMenu L n`:
* the per-type widths at `b_w ≤ b′` fit the width bound `W = sr2lakW L n` (`nO ≤ W`,
  `ap + tp ≤ W`), so every seed code is `< H = sr2lakH L n` (`sr2lakzm_nseed_le`);
* the refined groups are distinct pairs in `[0, nb) × [0, H)` (`sr2lakzm_grp_le`);
* copy counts are `≤ 2K ≤ B` (`sr2lakzm_kk_le`);
* `sr2lakzm_ent_mem`.
-/

/-
Stub history: sr2lakas_Csz was FALSE as first stated (price/isize/work need #RepsX ≈ 2^{17mF}/17^{dX});
fixed by main: Sr2lakaGoodX φ := PInj ∧ #RepsX·17^dX ≤ 2·2^{17mF}; degenerate family has digits, DegC
is ∀ good φ under Sr2lakaGoodInjD. The frame at φ is definitionally
sr2lakfFrame (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ) (sr2lagPts lay φ π) π in both cases.

* SzMenu (sr2lakzm): `sr2lakzm_ent_mem` (entry ∈ sr2lakMenu L n at EVERY φ), widths, seeds, grp, kk.
* SzGrp (sr2lakzg): group/block sums, `sr2lakzg_blk_le`, `sr2lakzg_blk_sum`, `sr2lakzg_dims`.
* SzBC (sr2lakzc): `sr2lakzc_content`, `sr2lakzc_numI` (numI ≤ BC^t at every φ, needs 0 < nw).
* SzRP (sr2lakzr), NEW: `sr2lakzr_nRP hk hL n hbig hsp hn hη hdom π hR φ` : nRP ≤ AC^t at EVERY φ
  (hbig: 8 ≤ b_w σ; hsp: 13 ≤ (b′ − b_w)σ; hR: numR ≤ N^{R+η}). Pieces: `sr2lakzr_gen` (any layout),
  `sr2lakzr_blk` (per type: 2^{uT}17^{rho}·NOrb ≤ 2^{e_AC}17^{dZ}, dense via sr2lakry_norb_le +
  sr2lakrc_phi), `sr2lakzr_tgtW` (numR < tgtW), `sr2lakzr_spare c : ∃ n0, ∀ n ≥ n0, c ≤ (b′−b_w)σ`.
* SzMP (sr2lakzp), NEW: `sr2lakzp_nMP hk hL n hbig hsp hn hη hdom π hJ hS φ` : nMP ≤ AB^t at EVERY φ
  (hJ: numJ ≤ nP·SLOTS, hS: SLOTS ≤ N^{S.w − G + η}; both from Sr2lcPre.pool). Pieces:
  `sr2lakzp_gen`, `sr2lakzp_blk` (sl = W w − W G = `sr2lakzpSl`), `sr2lakzp_slots`.
* SzT (sr2lakzt), NEW: `sr2lakzt_nB_le` (nB ≤ Lr + nb), `sr2lakzt_t_le` (t ≤ sr2lakztC L·(log₂N+1),
  needs 1 ≤ b_w and η ≤ ηmax) — the upper half of tlog/tsz (tlog: ent.2 = sr2lakM L, so
  K0 ≥ M·sr2lakztC L).
* SzFr (sr2lakzf), NEW: `sr2lakzf_frame hk hL n hbig hsp hn hη hpre φ` : the whole conclusion of
  PosC.sz / DegC.sz (ent ∈ menu, numI ≤ BC^t, nRP ≤ AC^t, nMP ≤ AB^t) at EVERY φ from Sr2lcPre
  (rc.lay η N es is sr2lakLay L n η N es, rc.M = sr2lakM L definitionally).

Remaining, in order:
1. Sr2lakoSizeOK fields for sr2lakFamOf fd and sr2lakDegFam:
   - tlog (from sr2lakzt_t_le), tsz (needs a LOWER bound t ≥ (log₂N+1)/(c·b_w·K) for N large, as in
     nested sr2lnkv_T_ge/sr2lnkv_tsz; numR·numJ ≤ N^{R+B−G+2η} with rates bounded via hset).
   - price/isize/work use GoodInj.2: nOut ≤ 2^US·(nP/srcW+1)·2·2^{17mF}/17^{dX}; ledger
     sr2lak_budget_mix, sr2lak_entry_price, sr2lak_K_spec; nested analogs sr2lnkz_price,
     sr2lnkw_work_gen (generic work bound, reusable as is).
   - sz: nd, rad, nCls, nOut, nPv ≤ N^{K0} (sr2lnkw_sz-like).
   - sizes: tuples have cI = numI etc. (sr2lakFamOf_tup_mem); degenerate tups = [] so vacuous.
2. Assemble `sr2lakas_Csz_done : type_of% @sr2lakas_Csz`: n0 from sr2lakrk_bw_big (8 ≤ b_w σ),
   sr2lakzr_spare L 13, sr2lakrk_bw_ge 1 (0 < nw: nw = n − n/D ≥ 1 for n ≥ 2, D ≥ 2);
   PosC.sz/DegC.sz: ⟨sr2lakzm_ent_mem, sr2lakzc_numI, sr2lakzr_nRP, sr2lakzp_nMP⟩ with hR/hI from
   hpre.size, hJ/hS from hpre.pool (.2.2.1 and the last conjunct), hdom := hpre.dom.
Pitfalls: `set lay := sr2lakLay …` shadows φ (φ✝ type mismatch), so prove generic lemmas over
any `lay` and instantiate. `obtain` on a statement with `let` (sr2lakst_mix_dims) fails in
generalize; use `.1/.2` projections. `set G := (sr2lagGrp φ).length` breaks attach proofs.
`sr2lagNOrb lay β = (univ.image (sr2lagLRepT (lay.ty β))).card` is rfl. After `rw [hty]` on a
goal, `show` with `set` variables may fail (not defeq up to reducible): pass hypotheses stated on
`sr2lakTy L n j` instead (see sr2lakzr_blk dense case). `push_neg` is deprecated: `push Not`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Width bounds -/

theorem sr2lakzm_sum_abs_nonneg : ∀ l : List ℚ, 0 ≤ (l.map fun r => |r|).sum
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons]
    have := sr2lakzm_sum_abs_nonneg l
    have := abs_nonneg x
    linarith

theorem sr2lakzm_abs_le_sum {q : ℚ} : ∀ {l : List ℚ}, q ∈ l → |q| ≤ (l.map fun r => |r|).sum
  | [], h => absurd h List.not_mem_nil
  | x :: l, h => by
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · have := sr2lakzm_sum_abs_nonneg l; linarith
    · have := sr2lakzm_abs_le_sum h'; have := abs_nonneg x; linarith

/-- The total rate magnitude `Σ_j Σ_r |r|` in the width bound. -/
noncomputable def sr2lakzmS (L : Sr2LaySpec) (i : Fin L.nb) : ℚ :=
  ((sr2lakRatesOf (L.blk i)).map fun r => |r|).sum

theorem sr2lakzm_W_eq (L : Sr2LaySpec) (n : ℕ) :
    sr2lakW L n = sr2lakBp L n * (1 + ⌈∑ i : Fin L.nb, sr2lakzmS L i⌉₊) := rfl

theorem sr2lakzm_blk_le_W (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) {x : ℚ}
    (hx : x ≤ sr2lakzmS L j) : (sr2lakBw L n : ℚ) * x ≤ sr2lakW L n := by
  have hS : sr2lakzmS L j ≤ ∑ i : Fin L.nb, sr2lakzmS L i :=
    Finset.single_le_sum (fun i _ => sr2lakzm_sum_abs_nonneg _) (mem_univ j)
  have hc := Nat.le_ceil (∑ i : Fin L.nb, sr2lakzmS L i)
  have hbw : (sr2lakBw L n : ℚ) ≤ sr2lakBp L n := by exact_mod_cast sr2lakBw_le L n
  have h0 : (0 : ℚ) ≤ sr2lakBw L n := Nat.cast_nonneg _
  rw [sr2lakzm_W_eq]
  generalize ⌈∑ i : Fin L.nb, sr2lakzmS L i⌉₊ = c at hc ⊢
  generalize ∑ i : Fin L.nb, sr2lakzmS L i = s at hS hc
  push_cast
  have hbp0 : (0 : ℚ) ≤ sr2lakBp L n := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg _
  rcases le_or_gt x 0 with hx0 | hx0
  · have : (sr2lakBw L n : ℚ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hx0
    have : (0 : ℚ) ≤ (sr2lakBp L n : ℚ) * (1 + c) := by positivity
    linarith
  · calc (sr2lakBw L n : ℚ) * x ≤ sr2lakBp L n * x := mul_le_mul_of_nonneg_right hbw hx0.le
      _ ≤ sr2lakBp L n * (1 + c) := by
        apply mul_le_mul_of_nonneg_left _ hbp0
        linarith

section Widths

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Per-type widths fit `W`**: `nO ≤ W` and `ap + tp ≤ W`. -/
theorem sr2lakzm_widths (j : Fin L.nb) :
    (sr2lakTy L n j).nO ≤ sr2lakW L n ∧ (sr2lakTy L n j).ap + (sr2lakTy L n j).tp ≤ sr2lakW L n := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hAff := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have hvy0 := hAff.vy_pos
  have hvt0 := hAff.vt_pos
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw ((L.blk j).s.B - (L.blk j).w)
      (L.blk j).s.R (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense
      (sr2lakstTy L n j)) (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hmem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
    fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have hWs : ∀ s ∈ a.O.sites, ((sr2lakrW (sr2lakBw L n) s.2 : ℕ) : ℚ) = sr2lakBw L n * s.2 :=
    fun s hs => hmem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hAff.masksO s hs).2.2.le
  obtain ⟨eN, -, -, -⟩ := sr2lakry_section (bw := sr2lakBw L n) (sites := a.O.sites)
    (ws := a.O.weights) (ps := [pw.1, pw.2]) hAff.masksO hWs
  have hRm : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw,
      q ∈ sr2lakRatesOf (L.blk j) := fun q hq => sr2lak_affRate_mem hr hq
  have hvy := hmem a.vy (by simp [sr2lakAffRates]) (by linarith [hAff.vy_pos])
  have hvt := hmem a.vt (by simp [sr2lakAffRates]) (by linarith [hAff.vt_pos])
  constructor
  · have e1 : (sr2lakTy L n j).nO = (sr2lakrMasks (sr2lakBw L n) a.O.sites).length := by
      rw [hty]; rfl
    have hm : (srEvalMaskSection 17 a.O.sites a.O.weights [pw.1, pw.2]).mass ≤
        sr2lakzmS L j := by
      have hin : (sr2LEvalO a pw.1 pw.2).mass ∈ sr2lakRatesOf (L.blk j) :=
        hRm _ (by simp [sr2lakAffRates])
      exact (le_abs_self _).trans (sr2lakzm_abs_le_sum hin)
    have := sr2lakzm_blk_le_W L n j hm
    rw [← eN] at this
    rw [e1]; exact_mod_cast this
  · have e2 : (sr2lakTy L n j).ap + (sr2lakTy L n j).tp =
        sr2lakrW (sr2lakBw L n) a.vy + sr2lakrW (sr2lakBw L n) a.vt := by rw [hty]; rfl
    have hsub : [a.vy, a.vt].Sublist (sr2lakRatesOf (L.blk j)) := by
      unfold sr2lakRatesOf; rw [hr]
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      unfold sr2lakAffRates
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
      repeat (first | exact List.nil_sublist _ | apply List.Sublist.cons_cons | apply List.Sublist.cons)
    have hs : |a.vy| + |a.vt| ≤ sr2lakzmS L j := by
      have := (hsub.map fun r => |r|).sum_le_sum (fun x hx => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg r)
      simpa [sr2lakzmS] using this
    have h2 : a.vy + a.vt ≤ sr2lakzmS L j :=
      (add_le_add (le_abs_self _) (le_abs_self _)).trans hs
    have := sr2lakzm_blk_le_W L n j h2
    have h3 : ((sr2lakrW (sr2lakBw L n) a.vy + sr2lakrW (sr2lakBw L n) a.vt : ℕ) : ℚ) ≤
        sr2lakW L n := by push_cast; rw [hvy, hvt]; linarith
    rw [e2]; exact_mod_cast h3

/-- `NSeed` is monotone in the widths. -/
theorem sr2lakzm_nseed_mono {τ : Sr2lakTy} {W : ℕ} (hO : τ.nO ≤ W) (hAT : τ.ap + τ.tp ≤ W) :
    sr2lagNSeed τ ≤ (Nat.factorial W * 272 ^ W) ^ 2 ^ W := by
  unfold sr2lagNSeed sr2lagSeedW
  have hb : Nat.factorial τ.nO * 272 ^ τ.nO ≤ Nat.factorial W * 272 ^ W :=
    Nat.mul_le_mul (Nat.factorial_le hO) (Nat.pow_le_pow_right (by norm_num) hO)
  have hpos : 0 < Nat.factorial W * 272 ^ W := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  calc (Nat.factorial τ.nO * 272 ^ τ.nO) ^ 2 ^ (τ.ap + τ.tp)
      ≤ (Nat.factorial W * 272 ^ W) ^ 2 ^ (τ.ap + τ.tp) := Nat.pow_le_pow_left hb _
    _ ≤ _ := Nat.pow_le_pow_right hpos (Nat.pow_le_pow_right (by norm_num) hAT)

include hk hL in
theorem sr2lakzm_nseed_le (j : Fin L.nb) : sr2lagNSeed (sr2lakTy L n j) ≤ sr2lakH L n :=
  sr2lakzm_nseed_mono (sr2lakzm_widths hk hL n j).1 (sr2lakzm_widths hk hL n j).2

end Widths

/-! ## 2. Groups and copies -/

section Groups

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakzm_ty_eq {β : ℕ} (hβ : β < (sr2lakLay L n η N es).nB) :
    ∃ h : (sr2lakLay L n η N es).blkTy β < L.nb,
      (sr2lakLay L n η N es).ty β = sr2lakTy L n ⟨_, h⟩ := by
  have h : (sr2lakLay L n η N es).blkTy β < L.nb := sr2lakro_blkTy_lt L n η N es β hβ
  refine ⟨h, ?_⟩
  show sr2lakTys L n _ = _
  unfold sr2lakTys; rw [dif_pos h]

include hk hL in
/-- Every refined group is a pair in `[0, nb) × [0, H)`. -/
theorem sr2lakzm_grp_mem (φ : Sr2lakDig (sr2lakLay L n η N es)) {r : ℕ × ℕ}
    (hr : r ∈ sr2lagGrp φ) : r.1 < L.nb ∧ r.2 < sr2lakH L n := by
  obtain ⟨β, hβ, rfl⟩ := (sr2lag_mem_grp φ).1 hr
  obtain ⟨h, hty⟩ := sr2lakzm_ty_eq n η N es hβ
  refine ⟨h, ?_⟩
  have := sr2lag_seed_lt φ β
  rw [hty] at this
  exact lt_of_lt_of_le this (sr2lakzm_nseed_le hk hL n _)

include hk hL in
/-- **At most `nb · H` refined groups.** -/
theorem sr2lakzm_grp_le (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    (sr2lagGrp φ).length ≤ L.nb * sr2lakH L n := by
  have hnd := sr2hpl_grp_nodup φ
  rw [← List.toFinset_card_of_nodup hnd]
  calc (sr2lagGrp φ).toFinset.card ≤ (range L.nb ×ˢ range (sr2lakH L n)).card := by
        apply card_le_card
        intro r hr
        rw [List.mem_toFinset] at hr
        obtain ⟨h1, h2⟩ := sr2lakzm_grp_mem hk hL n η N es φ hr
        exact mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩
    _ = L.nb * sr2lakH L n := by rw [card_product, card_range, card_range]

/-- Copy counts against the grouping constant (generic layout). -/
theorem sr2lakzm_kk_le_gen {lay : Sr2lakLay} (φ : Sr2lakDig lay) {K : ℕ} (hK : 0 < K)
    (ht : lay.t = max 1 (lay.nB / K)) (g : ℕ) : sr2lagKK φ g ≤ 2 * K := by
  have hlen : (sr2lagGBlks φ g).length ≤ lay.nB := by
    unfold sr2lagGBlks
    exact (List.length_filter_le _ _).trans (by simp)
  have htp : 0 < lay.t := by rw [ht]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨-, h2⟩ := sr2hpl_copies_bounds (len := (sr2lagGBlks φ g).length) htp
  show sr2itCopies lay.t (sr2lagGBlks φ g).length ≤ 2 * K
  generalize sr2itCopies lay.t (sr2lagGBlks φ g).length = c at h2 ⊢
  generalize (sr2lagGBlks φ g).length = len at h2 hlen
  generalize lay.t = t at ht htp h2
  generalize lay.nB = nB at ht hlen
  have hd := Nat.div_add_mod nB K
  have hm := Nat.mod_lt nB hK
  rcases Nat.lt_or_ge (nB / K) 1 with h0 | h1
  · have h00 : nB / K = 0 := Nat.lt_one_iff.1 h0
    have : t = 1 := by rw [ht, h00]; rfl
    subst this
    have : nB < K := by
      rcases Nat.div_eq_zero_iff.1 h00 with h | h
      · omega
      · exact h
    omega
  · have htd : t = nB / K := by rw [ht]; omega
    by_contra hc
    have hc' : 2 * K + 1 ≤ c := by omega
    have h3 : t * (2 * K + 1) ≤ t * c := Nat.mul_le_mul_left _ hc'
    have h4 : K ≤ t * K := Nat.le_mul_of_pos_left K htp
    rw [← htd, Nat.mul_comm] at hd
    have h5 : t * (2 * K + 1) = 2 * (t * K) + t := by ring
    have h2' : t * c + 1 ≤ len + t := by omega
    linarith

/-- **Copy counts are at most `2K ≤ B`.** -/
theorem sr2lakzm_kk_le (φ : Sr2lakDig (sr2lakLay L n η N es)) (g : ℕ) :
    sr2lagKK φ g ≤ sr2lakB L n := by
  have h := sr2lakzm_kk_le_gen φ (sr2lakK_pos L n) rfl g
  have hB : 2 * sr2lakK L n ≤ sr2lakB L n := by unfold sr2lakB; omega
  exact h.trans hB

include hk hL in
/-- The base type of a present group is a spec type. -/
theorem sr2lakzm_gty_lt (φ : Sr2lakDig (sr2lakLay L n η N es)) {g : ℕ}
    (hg : g < (sr2lagGrp φ).length) : (sr2lagGTy φ g).1 < L.nb := by
  have : sr2lagGTy φ g ∈ sr2lagGrp φ := by
    simp only [sr2lagGTy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg,
      Option.getD_some]
    exact List.getElem_mem hg
  exact (sr2lakzm_grp_mem hk hL n η N es φ this).1

end Groups

/-! ## 3. The entry -/

section Ent

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

include hk hL in
theorem sr2lakzm_fac (j : Fin L.nb) : (sr2lakTy L n j).fac = sr2laTy L (sr2lakMult L n) j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  unfold sr2lakTy; rw [show (sr2lakTyR (sr2lakTy0 L n j) (sr2lakM L)).fac = (sr2lakTy0 L n j).fac
    from rfl, sr2lakro_ty0_eq n j hr]
  rfl

include hk hL in
/-- **The groups of the entry**: `sr2lagEnt` is the refined menu entry of `(type, copies)`. -/
theorem sr2lakzm_ent_eq (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    ∃ l : List (Fin L.nb × ℕ), l.length = (sr2lagGrp φ).length ∧
      (∀ p ∈ l, p.2 ≤ sr2lakB L n) ∧
      sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ = (l.map (sr2lakRFac L n), sr2lakM L) := by
  set G := (sr2lagGrp φ).length
  refine ⟨(List.range G).attach.map fun g =>
      (⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩,
        sr2lagKK φ g.1), by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hp
    exact sr2lakzm_kk_le n η N es φ _
  · unfold sr2lagEnt
    congr 1
    rw [List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (List.range G), List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, sr2lakRFac]
    congr 1
    have hg := sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)
    show (sr2lakTys L n (sr2lagGTy φ g.1).1).fac = _
    unfold sr2lakTys; rw [dif_pos hg]
    exact sr2lakzm_fac hk hL n _

include hk hL in
/-- **The entry is on the menu** at every digit vector. -/
theorem sr2lakzm_ent_mem (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ ∈ sr2lakMenu L n := by
  obtain ⟨l, hl, hk', he⟩ := sr2lakzm_ent_eq hk hL n η N es φ
  rw [he]
  exact sr2lakMenu_mem L n (hl ▸ sr2lakzm_grp_le hk hL n η N es φ) hk'

end Ent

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
# W16(a) affine kind RAM, wFrame item (e): the menu index (`ModSr2LayAffineKindRamFrIe`)

Prefix `sr2lakrfi`. Pure math. The index of a list in `sr2lakLists xs G` (all lists of length
`≤ G` over `xs`) in closed form:

    idx (x₀ :: … :: x_{L−1}) = Σ_{q < L} (1 + ix(x_q) · N_{G−1−q}),   N_0 = 1, N_{k+1} = 1 + m·N_k

(`m = |xs|`, `ix` an index function of `xs`): `sr2lakrfi_get` (`(sr2lakLists xs G)[idx l]? = some l`)
and `sr2lakrfi_idx_sum` (the closed form). For the affine menu (`xs` = pairs `(j, k)`, `j < nb`,
`k ≤ B`, `ix (j, k) = j·(B+1) + k`), `sr2lakrfi_menu`: the entry of a digit vector is
`(sr2lakMenu L n)[ie]?` at `ie = Σ_{g < G} (1 + (GTy g .1 · (B+1) + kk g) · N_{nb·H − 1 − g})`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lists

variable {α : Type*}

/-- The number of lists of length `≤ g` over `m` letters. -/
def sr2lakrfiN (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | g + 1 => 1 + m * sr2lakrfiN m g

theorem sr2lakrfi_len (xs : List α) : ∀ g, (sr2lakLists xs g).length = sr2lakrfiN xs.length g
  | 0 => rfl
  | g + 1 => by
    simp only [sr2lakLists, List.length_cons, sr2lakrfiN, List.length_flatMap, List.length_map,
      sr2lakrfi_len xs g, List.map_const', List.sum_replicate, smul_eq_mul]
    ring

/-- The index of a list. -/
def sr2lakrfiIdx (ix : α → ℕ) (m : ℕ) : ℕ → List α → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | g + 1, x :: l => 1 + ix x * sr2lakrfiN m g + sr2lakrfiIdx ix m g l

theorem sr2lakrfi_flat_get {β : Type*} (f : α → List β) (N : ℕ) (hN : ∀ y, (f y).length = N) :
    ∀ (xs : List α) (i j : ℕ) (hi : i < xs.length), j < N →
      (xs.flatMap f)[i * N + j]? = (f xs[i])[j]?
  | [], i, _, hi, _ => absurd hi (by simp)
  | y :: ys, 0, j, _, hj => by
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hN]; exact hj)]
  | y :: ys, i + 1, j, hi, hj => by
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [hN]; nlinarith), hN,
        show (i + 1) * N + j - N = i * N + j by rw [Nat.add_mul, one_mul]; omega]
      exact sr2lakrfi_flat_get f N hN ys i j (by simpa using hi) hj

theorem sr2lakrfi_idx_lt (ix : α → ℕ) (m : ℕ) :
    ∀ (g : ℕ) (l : List α), (∀ x ∈ l, ix x < m) → sr2lakrfiIdx ix m g l < sr2lakrfiN m g
  | 0, _, _ => by simp [sr2lakrfiIdx, sr2lakrfiN]
  | g + 1, [], _ => by simp [sr2lakrfiIdx, sr2lakrfiN]
  | g + 1, x :: l, hix => by
      have h1 := sr2lakrfi_idx_lt ix m g l fun y hy => hix y (by simp [hy])
      have h2 := hix x (by simp)
      simp only [sr2lakrfiIdx, sr2lakrfiN]
      have : (ix x + 1) * sr2lakrfiN m g ≤ m * sr2lakrfiN m g := Nat.mul_le_mul_right _ h2
      rw [Nat.add_mul, one_mul] at this
      omega

/-- **The index finds the list.** -/
theorem sr2lakrfi_get (xs : List α) (ix : α → ℕ) :
    ∀ (g : ℕ) (l : List α), l.length ≤ g →
      (∀ x ∈ l, ∃ h : ix x < xs.length, xs[ix x] = x) →
      (sr2lakLists xs g)[sr2lakrfiIdx ix xs.length g l]? = some l
  | 0, l, hl, _ => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; simp [sr2lakLists, sr2lakrfiIdx]
  | g + 1, [], _, _ => by simp [sr2lakLists, sr2lakrfiIdx]
  | g + 1, x :: l, hl, hxs => by
      have hl' : l.length ≤ g := by simpa using hl
      have hxs' : ∀ y ∈ l, ∃ h : ix y < xs.length, xs[ix y] = y := fun y hy => hxs y (by simp [hy])
      obtain ⟨hx1, hx⟩ := hxs x (by simp)
      simp only [sr2lakLists, sr2lakrfiIdx]
      rw [show 1 + ix x * sr2lakrfiN xs.length g + sr2lakrfiIdx ix xs.length g l =
        (ix x * sr2lakrfiN xs.length g + sr2lakrfiIdx ix xs.length g l) + 1 by omega,
        List.getElem?_cons_succ]
      rw [sr2lakrfi_flat_get (fun y => (sr2lakLists xs g).map (y :: ·)) (sr2lakrfiN xs.length g)
        (fun y => by simp [sr2lakrfi_len]) xs (ix x) _ hx1
        (sr2lakrfi_idx_lt ix xs.length g l fun y hy => (hxs' y hy).1)]
      rw [hx]
      simp only [List.getElem?_map, sr2lakrfi_get xs ix g l hl' hxs', Option.map_some]

/-- **The closed form** of the index. -/
theorem sr2lakrfi_idx_sum (ix : α → ℕ) (m : ℕ) :
    ∀ (g : ℕ) (l : List α), l.length ≤ g →
      sr2lakrfiIdx ix m g l = ∑ q ∈ range l.length,
        (1 + (l[q]?.map ix).getD 0 * sr2lakrfiN m (g - 1 - q))
  | 0, l, hl => by
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; simp [sr2lakrfiIdx]
  | g + 1, [], _ => by simp [sr2lakrfiIdx]
  | g + 1, x :: l, hl => by
      have hl' : l.length ≤ g := by simpa using hl
      simp only [sr2lakrfiIdx, List.length_cons]
      rw [sum_range_succ', sr2lakrfi_idx_sum ix m g l hl']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Nat.add_sub_cancel, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      rw [show g - (q + 1) = g - 1 - q by omega]

end Lists

/-! ## The affine menu -/

section Menu

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The letters of the affine menu. -/
noncomputable def sr2lakrfiXs (L : Sr2LaySpec) (n : ℕ) : List (Fin L.nb × ℕ) :=
  (List.finRange L.nb).flatMap fun j => (List.range (sr2lakB L n + 1)).map fun k => (j, k)

/-- The menu index of a digit vector, from its group types `ty g` and copy counts `kk g`. -/
def sr2lakrfiIe (m GG B G : ℕ) (ty kk : ℕ → ℕ) : ℕ :=
  ∑ g ∈ range G, (1 + (ty g * (B + 1) + kk g) * sr2lakrfiN m (GG - 1 - g))

theorem sr2lakrfi_xs_len : (sr2lakrfiXs L n).length = L.nb * (sr2lakB L n + 1) := by
  simp [sr2lakrfiXs, List.length_flatMap, List.map_const', List.sum_replicate]

theorem sr2lakrfi_xs_get {j : Fin L.nb} {k : ℕ} (hk : k ≤ sr2lakB L n) :
    (sr2lakrfiXs L n)[j.1 * (sr2lakB L n + 1) + k]? = some (j, k) := by
  unfold sr2lakrfiXs
  rw [sr2lakrfi_flat_get _ (sr2lakB L n + 1) (fun _ => by simp) _ j.1 k (by simp) (by omega)]
  simp [List.getElem?_range (show k < sr2lakB L n + 1 by omega)]

include hk hL in
/-- **The menu index**: entry `ie` of the affine menu is the digit vector's entry. -/
theorem sr2lakrfi_menu (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    (sr2lakMenu L n)[sr2lakrfiIe (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) (sr2lakB L n)
      (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1) (sr2lagKK φ)]? =
      some (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) := by
  set G := (sr2lagGrp φ).length
  set l : List (Fin L.nb × ℕ) := (List.range G).attach.map fun g =>
      (⟨(sr2lagGTy φ g.1).1, sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)⟩,
        sr2lagKK φ g.1) with hl
  have hlen : l.length = G := by simp [hl]
  have hget : ∀ q (h : q < l.length), l[q] =
      (⟨(sr2lagGTy φ q).1, sr2lakzm_gty_lt hk hL n η N es φ (by omega)⟩, sr2lagKK φ q) := by
    intro q h; simp [hl]
  have he : sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ = (l.map (sr2lakRFac L n), sr2lakM L) := by
    unfold sr2lagEnt
    congr 1
    rw [hl, List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (List.range G), List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, sr2lakRFac]
    congr 1
    have hg := sr2lakzm_gty_lt hk hL n η N es φ (List.mem_range.1 g.2)
    show (sr2lakTys L n (sr2lagGTy φ g.1).1).fac = _
    unfold sr2lakTys; rw [dite_cond_eq_true (eq_true hg)]
    exact sr2lakzm_fac hk hL n _
  let ix : Fin L.nb × ℕ → ℕ := fun p => p.1.1 * (sr2lakB L n + 1) + p.2
  have hmem : ∀ x ∈ l, ∃ h : ix x < (sr2lakrfiXs L n).length, (sr2lakrfiXs L n)[ix x] = x := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
    rw [hget q hq]
    have h := sr2lakrfi_xs_get n (j := ⟨(sr2lagGTy φ q).1, sr2lakzm_gty_lt hk hL n η N es φ (by omega)⟩)
      (sr2lakzm_kk_le n η N es φ q)
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨h1, h2⟩
  have hG : l.length ≤ L.nb * sr2lakH L n := hlen ▸ sr2lakzm_grp_le hk hL n η N es φ
  have hidx := sr2lakrfi_get (sr2lakrfiXs L n) ix _ l hG hmem
  rw [sr2lakrfi_idx_sum ix _ _ l hG, sr2lakrfi_xs_len] at hidx
  have hsum : (∑ q ∈ range l.length, (1 + (l[q]?.map ix).getD 0 *
      sr2lakrfiN (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n - 1 - q))) =
      sr2lakrfiIe (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) (sr2lakB L n) G
        (fun g => (sr2lagGTy φ g).1) (sr2lagKK φ) := by
    unfold sr2lakrfiIe
    rw [hlen]
    refine sum_congr rfl fun q hq => ?_
    have hq' : q < l.length := by rw [hlen]; exact mem_range.1 hq
    rw [List.getElem?_eq_getElem hq', Option.map_some, Option.getD_some, hget q hq']
  rw [hsum] at hidx
  rw [he]
  unfold sr2lakMenu sr2lakRMenu
  rw [List.getElem?_map]
  unfold sr2lakrfiXs at hidx
  rw [hidx]
  rfl

end Menu

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: every tuple has an edge (`ModSr2LayNestedKindRamTuAsP4`)

Prefix `sr2lnkrtTuAsP`. **`sr2lnkrtTuAsP_has`**: for `τ < (sr2lnktLab ..).nT` there is an edge `x ∈ sr2lcEdges inst π F`
with `lab.etup x = τ` (the `hhas` hypothesis of `sr2lnkrtTuChAFront_meets`, up to the indexing of the `EDGE` table).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section
variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)

theorem sr2lnkrtTuAsP_has {τ : ℕ} (hτ : τ < (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).nT) :
    ∃ x ∈ sr2lcEdges inst π F, (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x = τ := by
  have hτ' : τ < (sr2lnktTrips Γ t fp Y inst π F).length := hτ
  obtain ⟨x, hx, hxe⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1
    (List.getElem_mem (l := sr2lnktTrips Γ t fp Y inst π F) hτ')
  refine ⟨x, hx, ?_⟩
  show (sr2lnktTrips Γ t fp Y inst π F).idxOf (sr2lnktEdgeT Γ t fp Y π x) = τ
  rw [hxe]
  exact (sr2lnkt_trips_nodup Γ t fp Y inst π F).idxOf_getElem τ hτ'
end

end APSPResearch.Modular.SharedRows

end
end
