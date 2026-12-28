module

public import Submission.M10
public import Submission.M164
public import Submission.M187
public import Submission.M194
public import Submission.M356
public import Submission.M364
public import Submission.M57
public import Submission.M72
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
# Hub planner core, stage F RAM, part W (binary-search variant): one layer (`ModSr2Hub2PlanQCoreFRamWBsLay`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsLay pLB` (args `[_, idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, cnt, TJ, cap, 0,0,0,0,0,0,0,0, jl, jh]`, i.e. eight
zero words, then `jl` at local 22 and `jh` at local 23): like `sr2h2qcfw2Lay`, but only the part `[p0, p1)` of the cell run `CJ[CO q ..)` is scanned, where
`p0 = #(run entries < jl)` and `p1 = #(run entries < jh + 1)` are found by two calls of the lower bound `sr2h2qcfwbsLB` (program index `pLB`).
Records are those of the whole run (`sr2h2qcfw2Recs`) when `jinv` vanishes outside `[jl, jh]` and the run is sorted.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The frame of the layer procedure: locals `22` jl, `23` jh, `24` p0, `25` p1 after the old ones. -/
def sr2h2qcfwbsLF (idx RD nSub PCL PH ORIG MW CO CJ JINV cnt TJ cap D1 q sh pool lo len t tmp
    jl jh p0 p1 : ℤ) : List ℤ :=
  [0, idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, cnt, TJ, cap, D1, q, sh, pool, lo, len, t, tmp,
    jl, jh, p0, p1]

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfwbsLayHead_ends {μ : ℕ → ℤ} {idx RD nSub PCL PH ORIG MW CO CJ JINV cnt TJ cap : ℕ}
    {R1 R2 D1 D2 ca cb pa pb po lo hi jl jh : ℕ}
    (h1 : μ (RD + 6 * idx + 1) = R1) (h2 : μ (RD + 6 * idx + 2) = R2)
    (h3 : μ (RD + 6 * idx + 3) = D1) (h4 : μ (RD + 6 * idx + 4) = D2)
    (hca : μ (PCL + (R1 * nSub + R2)) = ca) (hcb : μ (PCL + (D1 * nSub + D2)) = cb)
    (hpa : μ (PH + ca) = pa) (hpb : μ (PH + cb) = pb) (hpo : μ (ORIG + R2) = po)
    (hlo : μ (CO + (D1 * nSub + D2)) = lo) (hhi : μ (CO + (D1 * nSub + D2) + 1) = hi)
    (hlh : lo ≤ hi)
    (hsp : RD + 6 * idx + 5 < lim.space ∧ PCL + (R1 * nSub + R2) < lim.space ∧
      PCL + (D1 * nSub + D2) < lim.space ∧ PH + ca < lim.space ∧ PH + cb < lim.space ∧
      ORIG + R2 < lim.space ∧ CO + (D1 * nSub + D2) + 1 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((R1 * nSub + R2) + (D1 * nSub + D2) +
      ca + cb + pa + pb + lo + hi + MW + 2 * MW + R1 + R2 + D1 + D2 : ℕ) ≤ lim.word)
    (hpoW : (po : ℤ) ≤ lim.word)
    (hpaMW : pa < MW) (hpbMW : pb < MW) :
    Ends lim P d sr2h2qcfw2LayHead
      ⟨frame (sr2h2qcfwbsLF idx RD nSub PCL PH ORIG MW CO CJ JINV cnt TJ cap 0 0 0 0 0 0 0 0 jl jh 0 0), μ⟩ 2000
      fun σ => σ = ⟨frame (sr2h2qcfwbsLF idx RD nSub PCL PH ORIG MW CO CJ JINV cnt TJ cap D1
        (D1 * nSub + D2) (sr2h2qcfw2Sh MW pa pb) po lo (hi - lo) 0 pa jl jh 0 0), μ⟩ := by
  obtain ⟨sp1, sp2, sp3, sp4, sp5, sp6, sp7⟩ := hsp
  have hA : (((R1 * nSub + R2) + (D1 * nSub + D2) +
      ca + cb + pa + pb + lo + hi + MW + 2 * MW + R1 + R2 + D1 + D2 : ℕ) : ℤ) ≤ lim.word := hW
  push_cast at hA
  have z1 : (0 : ℤ) ≤ (R1 : ℤ) * nSub := by positivity
  have z2 : (0 : ℤ) ≤ (D1 : ℤ) * nSub := by positivity
  have w1 : (D1 : ℤ) ≤ lim.word := by omega
  have e1 : μ (((RD : ℤ) + 6 * idx + 1).toNat) = R1 := sr2h2qcfrr_ld (by push_cast; ring) h1
  have e2 : μ (((RD : ℤ) + 6 * idx + 2).toNat) = R2 := sr2h2qcfrr_ld (by push_cast; ring) h2
  have e3 : μ (((RD : ℤ) + 6 * idx + 3).toNat) = D1 := sr2h2qcfrr_ld (by push_cast; ring) h3
  have e4 : μ (((RD : ℤ) + 6 * idx + 4).toNat) = D2 := sr2h2qcfrr_ld (by push_cast; ring) h4
  have eca : μ (((PCL : ℤ) + R1 * nSub + R2).toNat) = ca :=
    sr2h2qcfrr_ld (by push_cast; ring) hca
  have ecb : μ (((PCL : ℤ) + (D1 * nSub + D2)).toNat) = cb :=
    sr2h2qcfrr_ld (by push_cast; ring) hcb
  have epa : μ (((PH : ℤ) + ca).toNat) = pa := sr2h2qcfrr_ld rfl hpa
  have epb : μ (((PH : ℤ) + cb).toNat) = pb := sr2h2qcfrr_ld rfl hpb
  have epo : μ (((ORIG : ℤ) + R2).toNat) = po := sr2h2qcfrr_ld rfl hpo
  have elo : μ (((CO : ℤ) + (D1 * nSub + D2)).toNat) = lo := sr2h2qcfrr_ld (by push_cast; ring) hlo
  have ehi : μ (((CO : ℤ) + (D1 * nSub + D2) + 1).toNat) = hi :=
    sr2h2qcfrr_ld (by push_cast; ring) hhi
  light_set (D1 : ℤ) using e3, sr2h2qcfwbsLF
  have w2 : (R1 : ℤ) ≤ lim.word := by omega
  have w3 : (R2 : ℤ) ≤ lim.word := by omega
  have w4 : (D2 : ℤ) ≤ lim.word := by omega
  have w5 : (ca : ℤ) ≤ lim.word := by omega
  have w6 : (cb : ℤ) ≤ lim.word := by omega
  have w7 : (pa : ℤ) ≤ lim.word := by omega
  have w8 : (pb : ℤ) ≤ lim.word := by omega
  have w9 : (po : ℤ) ≤ lim.word := by omega
  have w10 : (lo : ℤ) ≤ lim.word := by omega
  have w11 : (hi : ℤ) ≤ lim.word := by omega
  light_set ((D1 * nSub + D2 : ℕ) : ℤ) using e4, sr2h2qcfwbsLF
  light_set (pa : ℤ) using e1, e2, eca, epa, sr2h2qcfwbsLF
  light_set (pb : ℤ) using ecb, epb, sr2h2qcfwbsLF
  light_if hlt hge : (pa : ℤ) < (pb : ℤ) using sr2h2qcfwbsLF
  · light_set ((pa + MW - pb : ℕ) : ℤ) using sr2h2qcfwbsLF
    light_set (po : ℤ) using epo, e2, sr2h2qcfwbsLF
    light_set (lo : ℤ) using elo, sr2h2qcfwbsLF
    light_set ((hi : ℤ) - lo) using ehi, elo, sr2h2qcfwbsLF
    have hlt' : pa < pb := by exact_mod_cast hlt
    have hsh : sr2h2qcfw2Sh MW pa pb = pa + MW - pb := by simp [sr2h2qcfw2Sh, hlt']
    rw [hsh]
    simp [sr2h2qcfwbsLF, setLocal]
  · light_set ((pa - pb : ℕ) : ℤ) using sr2h2qcfwbsLF
    light_set (po : ℤ) using epo, e2, sr2h2qcfwbsLF
    light_set (lo : ℤ) using elo, sr2h2qcfwbsLF
    light_set ((hi : ℤ) - lo) using ehi, elo, sr2h2qcfwbsLF
    have hlt' : ¬ pa < pb := by intro h; exact hge (by exact_mod_cast h)
    have hsh : sr2h2qcfw2Sh MW pa pb = pa - pb := by simp [sr2h2qcfw2Sh, hlt']
    rw [hsh]
    simp [sr2h2qcfwbsLF, setLocal]



/-! ### The loop over the run -/

/-- Constants of the layer loop (after the head). -/
structure Sr2h2qcfwbsLC where
  idx : ℕ
  RD : ℕ
  nSub : ℕ
  PCL : ℕ
  PH : ℕ
  ORIG : ℕ
  MW : ℕ
  CO : ℕ
  CJ : ℕ
  JINV : ℕ
  TJ : ℕ
  cap : ℕ
  c0 : ℕ
  D1 : ℕ
  q : ℕ
  sh : ℕ
  pool : ℕ
  lo : ℕ
  len : ℕ
  jl : ℕ
  jh : ℕ
  p0 : ℕ
  p1 : ℕ

namespace Sr2h2qcfwbsLC

/-- The frame in the loop. -/
def fr (c : Sr2h2qcfwbsLC) (cnt t : ℕ) (tmp : ℤ) : List ℤ :=
  sr2h2qcfwbsLF c.idx c.RD c.nSub c.PCL c.PH c.ORIG c.MW c.CO c.CJ c.JINV cnt c.TJ c.cap c.D1 c.q
    c.sh c.pool c.lo c.len t tmp c.jl c.jh c.p0 c.p1

/-- The written region of the four arrays for `ℓ` records. -/
def Wr (c : Sr2h2qcfwbsLC) (ℓ x : ℕ) : Prop :=
  (c.TJ + c.c0 ≤ x ∧ x < c.TJ + c.c0 + ℓ) ∨
  (c.TJ + c.cap + c.c0 ≤ x ∧ x < c.TJ + c.cap + c.c0 + ℓ) ∨
  (c.TJ + 2 * c.cap + c.c0 ≤ x ∧ x < c.TJ + 2 * c.cap + c.c0 + ℓ) ∨
  (c.TJ + 3 * c.cap + c.c0 ≤ x ∧ x < c.TJ + 3 * c.cap + c.c0 + ℓ)

end Sr2h2qcfwbsLC

/-- Loop invariant. -/
def sr2h2qcfwbsLayInv (c : Sr2h2qcfwbsLC) (μ : ℕ → ℤ) (run : List ℕ) (jinv : ℕ → ℕ) (t : ℕ)
    (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (tmp : ℤ),
    σ = ⟨frame (c.fr (c.c0 + (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t)).length) t tmp), μc⟩ ∧
    (∀ u (hu : u < (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t)).length),
      μc (c.TJ + c.c0 + u) = (((sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t))[u]).1 : ℕ) ∧
      μc (c.TJ + c.cap + c.c0 + u) = (((sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t))[u]).2.1 : ℕ) ∧
      μc (c.TJ + 2 * c.cap + c.c0 + u) =
        (((sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t))[u]).2.2.1 : ℕ) ∧
      μc (c.TJ + 3 * c.cap + c.c0 + u) =
        (((sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t))[u]).2.2.2 : ℕ)) ∧
    ∀ x, ¬ c.Wr (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t)).length x → μc x = μ x

theorem sr2h2qcfwbsRecs_take_succ (jinv : ℕ → ℕ) (D1 sh pool : ℕ) (run : List ℕ) (t : ℕ)
    (ht : t < run.length) :
    sr2h2qcfw2Recs jinv D1 sh pool (run.take (t + 1)) =
      sr2h2qcfw2Recs jinv D1 sh pool (run.take t) ++
        (if 0 < jinv (run[t]) then [(jinv (run[t]) - 1, D1, sh, pool)] else []) := by
  unfold sr2h2qcfw2Recs
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> simp


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfwbsLayRound (c : Sr2h2qcfwbsLC) {μ : ℕ → ℤ} {run : List ℕ} {jinv : ℕ → ℕ} {t : ℕ}
    {σ : State} (hrl : run.length = c.len) (ht : t < c.len)
    (hrun : ∀ u < c.len, μ (c.CJ + c.lo + u) = run.getD u 0)
    (hjv : ∀ u < c.len, μ (c.JINV + run.getD u 0) = jinv (run.getD u 0))
    (hout : ∀ u < c.len, (c.CJ + c.lo + u < c.TJ ∨ c.TJ + 4 * c.cap ≤ c.CJ + c.lo + u) ∧
      (c.JINV + run.getD u 0 < c.TJ ∨ c.TJ + 4 * c.cap ≤ c.JINV + run.getD u 0))
    (hcap : c.c0 + c.len ≤ c.cap) (hsp : c.TJ + 3 * c.cap + c.c0 + c.len ≤ lim.space)
    (hspR : ∀ u < c.len, c.CJ + c.lo + u < lim.space ∧ c.JINV + run.getD u 0 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hB : ∀ u < c.len, (jinv (run.getD u 0) : ℤ) ≤ lim.word)
    (hB2 : (c.D1 : ℤ) ≤ lim.word ∧ (c.sh : ℤ) ≤ lim.word ∧ (c.pool : ℤ) ≤ lim.word)
    (h : sr2h2qcfwbsLayInv c μ run jinv t σ) :
    Ends lim P d sr2h2qcfw2LayBody σ 800 fun σ' =>
      σ'.loc 20 = ↑t ∧ sr2h2qcfwbsLayInv c μ run jinv (t + 1)
        { loc := Function.update σ'.loc 20 (↑t + 1), mem := σ'.mem } := by
  obtain ⟨μc, tmp, rfl, hrec, hfr⟩ := h
  set L := (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t)).length with hL
  have hLle : L ≤ t := by
    rw [hL]; unfold sr2h2qcfw2Recs
    exact (List.length_filterMap_le _ _).trans (by simp)
  obtain ⟨hr1, hr2⟩ := hout t ht
  obtain ⟨hs1, hs2⟩ := hspR t ht
  have eJ : μc (((c.CJ : ℤ) + c.lo + t).toNat) = run.getD t 0 := by
    have : ((c.CJ : ℤ) + c.lo + t).toNat = c.CJ + c.lo + t := by omega
    rw [this, hfr _ (by unfold Sr2h2qcfwbsLC.Wr; omega)]; exact hrun t ht
  have eI : μc (((c.JINV : ℤ) + (run.getD t 0 : ℕ)).toNat) = jinv (run.getD t 0) := by
    have : ((c.JINV : ℤ) + (run.getD t 0 : ℕ)).toNat = c.JINV + run.getD t 0 := by omega
    rw [this, hfr _ (by unfold Sr2h2qcfwbsLC.Wr; omega)]; exact hjv t ht
  have hb := hB t ht
  have hs1' : (c.CJ : ℤ) + c.lo + t < lim.space := by exact_mod_cast hs1
  have hs2' : (c.JINV : ℤ) + (run.getD t 0 : ℕ) < lim.space := by exact_mod_cast hs2
  have hspz : ((c.TJ + 3 * c.cap + c.c0 + c.len : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  have hrt : run[t] = run.getD t 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨jv, hjvd⟩ : ∃ jv, run.getD t 0 = jv := ⟨_, rfl⟩
  rw [hjvd] at eJ eI hs2' hb hr2 hs2 hrt
  have eI' : μc (c.JINV + jv) = jinv jv := by
    rw [hfr _ (by unfold Sr2h2qcfwbsLC.Wr; omega)]; rw [← hjvd]; exact hjv t ht
  have eJ' : μc (c.CJ + c.lo + t) = jv := by
    rw [hfr _ (by unfold Sr2h2qcfwbsLC.Wr; omega)]; rw [← hjvd]; exact hrun t ht
  unfold sr2h2qcfw2LayBody
  light_set ((jinv jv : ℕ) : ℤ) using eJ, eI, eJ', eI', Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
  light_if hpos hz : (((0 : ℕ) : ℤ)) < (jinv jv : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
  · have hp0 : 0 < jinv jv := by exact_mod_cast hpos
    have hLc : c.c0 + L + 1 ≤ c.cap := by omega
    light_store (c.TJ + (c.c0 + L)) (((jinv jv - 1 : ℕ)) : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    light_store (c.TJ + c.cap + (c.c0 + L)) (c.D1 : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    light_store (c.TJ + 2 * c.cap + (c.c0 + L)) (c.sh : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    light_store (c.TJ + 3 * c.cap + (c.c0 + L)) (c.pool : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    light_set ((c.c0 + L + 1 : ℕ) : ℤ) using Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    have hrecs : sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take (t + 1)) =
        sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t) ++
          [(jinv jv - 1, c.D1, c.sh, c.pool)] := by
      rw [sr2h2qcfwbsRecs_take_succ jinv c.D1 c.sh c.pool run t (by omega), hrt, if_pos hp0]
    have hlen : (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take (t + 1))).length = L + 1 := by
      rw [hrecs]; simp [hL]
    refine ⟨by simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, frame],
      Function.update (Function.update (Function.update (Function.update μc (c.TJ + (c.c0 + L))
        ((jinv jv - 1 : ℕ) : ℤ)) (c.TJ + c.cap + (c.c0 + L)) (c.D1 : ℤ))
        (c.TJ + 2 * c.cap + (c.c0 + L)) (c.sh : ℤ)) (c.TJ + 3 * c.cap + (c.c0 + L)) (c.pool : ℤ),
      jinv jv, ?_, ?_, ?_⟩
    · rw [hlen]; simp only []
      rw [update_frame_setLocal]; simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, add_assoc]
    · intro u hu
      rw [hlen] at hu
      have hg : (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take (t + 1)))[u] =
          (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t) ++
            [(jinv jv - 1, c.D1, c.sh, c.pool)])[u]'(by rw [← hrecs]; omega) :=
        List.getElem_of_eq hrecs _
      rw [hg]
      by_cases hu' : u < L
      · rw [List.getElem_append_left (by omega)]
        obtain ⟨a1, a2, a3, a4⟩ := hrec u (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          assumption
      · have hu2 : u = L := by omega
        subst hu2
        rw [List.getElem_append_right (by omega)]
        simp only [← hL, Nat.sub_self, List.getElem_cons_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), show c.TJ + c.c0 + L = c.TJ + (c.c0 + L) by ring,
            Function.update_self]
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            show c.TJ + c.cap + c.c0 + L = c.TJ + c.cap + (c.c0 + L) by ring,
            Function.update_self]
        · rw [Function.update_of_ne (by omega),
            show c.TJ + 2 * c.cap + c.c0 + L = c.TJ + 2 * c.cap + (c.c0 + L) by ring,
            Function.update_self]
        · rw [show c.TJ + 3 * c.cap + c.c0 + L = c.TJ + 3 * c.cap + (c.c0 + L) by ring,
            Function.update_self]
    · intro x hx
      rw [hlen] at hx
      unfold Sr2h2qcfwbsLC.Wr at hx
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hfr x (by unfold Sr2h2qcfwbsLC.Wr; omega)
  · have hp0 : ¬ 0 < jinv jv := by intro h; exact hz (by exact_mod_cast h)
    light_skip
    have hrecs : sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take (t + 1)) =
        sr2h2qcfw2Recs jinv c.D1 c.sh c.pool (run.take t) := by
      rw [sr2h2qcfwbsRecs_take_succ jinv c.D1 c.sh c.pool run t (by omega), hrt, if_neg hp0,
        List.append_nil]
    refine ⟨by simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, frame], μc, jinv jv, ?_, ?_, ?_⟩
    · rw [hrecs, ← hL]
      simp only []
      rw [update_frame_setLocal]; simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF]
    · intro u hu
      have hu' : u < L := by rw [hL, ← hrecs]; exact hu
      simp only [List.getElem_of_eq hrecs hu]
      exact hrec u hu'
    · intro x hx
      rw [hrecs] at hx
      exact hfr x hx

/-- The layer procedure. Locals `14..21` as in `sr2h2qcfw2Lay`, `22` jl, `23` jh, `24` p0, `25` p1. -/
def sr2h2qcfwbsLay (pLB : ℕ) : Stmt :=
  sr2h2qcfw2LayHead ;;
  .call pLB [k 0, v 9 +' v 18, v 19, v 22] 24 ;;
  .call pLB [k 0, v 9 +' v 18, v 19, v 23 +' k 1] 25 ;;
  .set 18 (v 18 +' v 24) ;;
  .set 19 (v 25 -' v 24) ;;
  Stmt.for 20 (v 19) sr2h2qcfw2LayBody ;;
  .set 0 (v 11)

/-- Time of the layer procedure: `len` = run length, `s` = number of scanned entries. -/
def sr2h2qcfwbsLayT (len s : ℕ) : ℕ := s * 810 + 2 * sr2h2qcfwbsLBT len + 2200

set_option maxHeartbeats 8000000 in
/-- The scan of `[p0, p1)` and the return of the count. -/
theorem sr2h2qcfwbsLay_tail {μ : ℕ → ℤ} {idx RD nSub PCL PH ORIG MW CO CJ JINV c0 TJ cap D1 q sh pool
    lo len jl jh p0 p1 : ℕ} {pa : ℤ} {run : List ℕ} {jinv : ℕ → ℕ}
    (hrl : run.length = len)
    (hrun : ∀ u < len, μ (CJ + lo + u) = run.getD u 0)
    (hjv : ∀ u < len, μ (JINV + run.getD u 0) = jinv (run.getD u 0))
    (hout : ∀ u < len, (CJ + lo + u < TJ ∨ TJ + 4 * cap ≤ CJ + lo + u) ∧
      (JINV + run.getD u 0 < TJ ∨ TJ + 4 * cap ≤ JINV + run.getD u 0))
    (hcap : c0 + len ≤ cap) (hspw : TJ + 3 * cap + c0 + len ≤ lim.space)
    (hspR : ∀ u < len, CJ + lo + u < lim.space ∧ JINV + run.getD u 0 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hB : ∀ u < len, (jinv (run.getD u 0) : ℤ) ≤ lim.word)
    (hB2 : (D1 : ℤ) ≤ lim.word ∧ (sh : ℤ) ≤ lim.word ∧ (pool : ℤ) ≤ lim.word)
    (hcnt : ((c0 + len : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (Stmt.for 20 (v 19) sr2h2qcfw2LayBody ;; .set 0 (v 11))
      ⟨frame (sr2h2qcfwbsLF idx RD nSub PCL PH ORIG MW CO CJ JINV c0 TJ cap D1 q sh pool lo len 0 pa
        jl jh p0 p1), μ⟩ (len * 810 + 100)
      fun σ => σ.loc 0 = ((c0 + (sr2h2qcfw2Recs jinv D1 sh pool run).length : ℕ) : ℤ) ∧
        (∀ u (hu : u < (sr2h2qcfw2Recs jinv D1 sh pool run).length),
          σ.mem (TJ + c0 + u) = ((sr2h2qcfw2Recs jinv D1 sh pool run)[u]).1 ∧
          σ.mem (TJ + cap + c0 + u) = ((sr2h2qcfw2Recs jinv D1 sh pool run)[u]).2.1 ∧
          σ.mem (TJ + 2 * cap + c0 + u) = ((sr2h2qcfw2Recs jinv D1 sh pool run)[u]).2.2.1 ∧
          σ.mem (TJ + 3 * cap + c0 + u) = ((sr2h2qcfw2Recs jinv D1 sh pool run)[u]).2.2.2) ∧
        ∀ x, ¬ (Sr2h2qcfwbsLC.Wr ⟨idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, c0, D1, q,
          sh, pool, lo, len, jl, jh, p0, p1⟩ (sr2h2qcfw2Recs jinv D1 sh pool run).length x) →
          σ.mem x = μ x := by
  set c : Sr2h2qcfwbsLC := ⟨idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, c0, D1, q, sh,
    pool, lo, len, jl, jh, p0, p1⟩ with hc
  have hm : (len : ℤ) ≤ lim.word := by
    have : (len : ℤ) ≤ lim.space := by exact_mod_cast (by omega : len ≤ lim.space)
    omega
  have hB3 : (c.D1 : ℤ) ≤ lim.word ∧ (c.sh : ℤ) ≤ lim.word ∧ (c.pool : ℤ) ≤ lim.word := hB2
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 20) (hi := v 19)
    (T := len * 810 + 10)
    (Q := fun σ => sr2h2qcfwbsLayInv c μ run jinv len σ)
    (sr2h2qcfwbsLayInv c μ run jinv) len (fun _ => 800) ?s ?r ?d ?b hm ?t) ?_ ?_
  case s =>
    refine ⟨μ, pa, ?_, fun u hu => absurd hu (by simp [sr2h2qcfw2Recs]), fun x _ => rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, sr2h2qcfw2Recs, hc]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfwbsLayRound c (by omega) hj hrun hjv hout hcap hspw hspR hsw hB hB3 hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, t, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, hc]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, tmp, rfl, hrec, hfr⟩
    have htk : run.take len = run := by rw [← hrl]; exact List.take_length
    rw [htk] at hrec hfr ⊢
    have hcn : ((c.c0 + (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool run).length : ℕ) : ℤ) ≤
        lim.word := by
      have : (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool run).length ≤ len := by
        rw [← hrl]; unfold sr2h2qcfw2Recs
        exact List.length_filterMap_le _ _
      have h5 : c0 + (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool run).length ≤ c0 + len := by
        exact Nat.add_le_add_left this _
      exact le_trans (by exact_mod_cast h5) hcnt
    light_set ((c.c0 + (sr2h2qcfw2Recs jinv c.D1 c.sh c.pool run).length : ℕ) : ℤ) using
      Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF
    exact ⟨by simp [setLocal, Sr2h2qcfwbsLC.fr, sr2h2qcfwbsLF, hc, frame], hrec, hfr⟩
  · omega


theorem sr2h2qcfwbsRecs_slice {jinv : ℕ → ℕ} {D1 sh pool : ℕ} (run : List ℕ) {p0 p1 : ℕ}
    (hp : p0 ≤ p1) (hp1 : p1 ≤ run.length)
    (hz0 : ∀ u < p0, jinv (run.getD u 0) = 0)
    (hz1 : ∀ u, p1 ≤ u → u < run.length → jinv (run.getD u 0) = 0) :
    sr2h2qcfw2Recs jinv D1 sh pool ((run.drop p0).take (p1 - p0)) =
      sr2h2qcfw2Recs jinv D1 sh pool run := by
  have hrun : run = run.take p0 ++ ((run.drop p0).take (p1 - p0)) ++ run.drop p1 := by
    have h1 : run.drop p0 = (run.drop p0).take (p1 - p0) ++ (run.drop p0).drop (p1 - p0) :=
      (List.take_append_drop _ _).symm
    have h2 : (run.drop p0).drop (p1 - p0) = run.drop p1 := by
      rw [List.drop_drop]; congr 1; omega
    conv_lhs => rw [← List.take_append_drop p0 run, h1, h2]
    simp
  have hnil : ∀ l : List ℕ, (∀ a ∈ l, jinv a = 0) →
      sr2h2qcfw2Recs jinv D1 sh pool l = [] := by
    intro l hl
    unfold sr2h2qcfw2Recs
    rw [List.filterMap_eq_nil_iff]
    intro a ha
    simp [hl a ha]
  have hA : sr2h2qcfw2Recs jinv D1 sh pool (run.take p0) = [] := by
    refine hnil _ fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_take] at hu
    have := hz0 u (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hC : sr2h2qcfw2Recs jinv D1 sh pool (run.drop p1) = [] := by
    refine hnil _ fun a ha => ?_
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha
    rw [List.length_drop] at hu
    have := hz1 (p1 + u) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  conv_rhs => rw [hrun]
  unfold sr2h2qcfw2Recs at hA hC ⊢
  rw [List.filterMap_append, List.filterMap_append, hA, hC]
  simp

theorem sr2h2qcfwbsSlice_getD (run : List ℕ) {p0 n u : ℕ} (hu : u < n) (hn : p0 + n ≤ run.length) :
    ((run.drop p0).take n).getD u 0 = run.getD (p0 + u) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos hu]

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
# Part W (binary-search variant): the layer, main theorem (`ModSr2Hub2PlanQCoreFRamWBsLayM`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsLay_meets`: the layer procedure of `ModSr2Hub2PlanQCoreFRamWBsLay` appends exactly the records of the whole
cell run (`sr2h2qcfw2Recs`), in time `sr2h2qcfwbsLayT len s` with `s = Lbw run (jh+1) - Lbw run jl` scanned entries. Needs the run sorted,
`jl ≤ jh + 1`, and `jinv = 0` on run entries outside `[jl, jh]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfwbsLBT_nonneg (L : ℕ) : 0 ≤ sr2h2qcfwbsLBT L := Nat.zero_le _

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsLay_meets {p pLB : ℕ} (hp : P[p]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB) (hd : d + 1 ≤ lim.depth)
    {μ : ℕ → ℤ} {idx RD nSub PCL PH ORIG MW CO CJ JINV c0 TJ cap : ℕ}
    {R1 R2 D1 D2 ca cb pa pb po lo hi jl jh : ℕ} {run : List ℕ} {jinv : ℕ → ℕ}
    (h1 : μ (RD + 6 * idx + 1) = R1) (h2 : μ (RD + 6 * idx + 2) = R2)
    (h3 : μ (RD + 6 * idx + 3) = D1) (h4 : μ (RD + 6 * idx + 4) = D2)
    (hca : μ (PCL + (R1 * nSub + R2)) = ca) (hcb : μ (PCL + (D1 * nSub + D2)) = cb)
    (hpa : μ (PH + ca) = pa) (hpb : μ (PH + cb) = pb) (hpo : μ (ORIG + R2) = po)
    (hlo : μ (CO + (D1 * nSub + D2)) = lo) (hhi : μ (CO + (D1 * nSub + D2) + 1) = hi)
    (hlh : lo ≤ hi)
    (hsp : RD + 6 * idx + 5 < lim.space ∧ PCL + (R1 * nSub + R2) < lim.space ∧
      PCL + (D1 * nSub + D2) < lim.space ∧ PH + ca < lim.space ∧ PH + cb < lim.space ∧
      ORIG + R2 < lim.space ∧ CO + (D1 * nSub + D2) + 1 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((R1 * nSub + R2) + (D1 * nSub + D2) +
      ca + cb + pa + pb + lo + hi + MW + 2 * MW + R1 + R2 + D1 + D2 : ℕ) ≤ lim.word)
    (hpaMW : pa < MW) (hpbMW : pb < MW)
    (hrl : run.length = hi - lo)
    (hrun : ∀ u < hi - lo, μ (CJ + lo + u) = run.getD u 0)
    (hjv : ∀ u < hi - lo, μ (JINV + run.getD u 0) = jinv (run.getD u 0))
    (hout : ∀ u < hi - lo, (CJ + lo + u < TJ ∨ TJ + 4 * cap ≤ CJ + lo + u) ∧
      (JINV + run.getD u 0 < TJ ∨ TJ + 4 * cap ≤ JINV + run.getD u 0))
    (hcap : c0 + (hi - lo) ≤ cap) (hspw : TJ + 3 * cap + c0 + (hi - lo) ≤ lim.space)
    (hspR : ∀ u < hi - lo, CJ + lo + u < lim.space ∧ JINV + run.getD u 0 < lim.space)
    (hB : ∀ u < hi - lo, (jinv (run.getD u 0) : ℤ) ≤ lim.word)
    (hB2 : (D1 : ℤ) ≤ lim.word ∧ (sr2h2qcfw2Sh MW pa pb : ℤ) ≤ lim.word ∧ (po : ℤ) ≤ lim.word)
    (hcnt : ((c0 + (hi - lo) : ℕ) : ℤ) ≤ lim.word)
    (hsort : run.Pairwise (· ≤ ·)) (hjj : jl ≤ jh + 1)
    (hz : ∀ u < hi - lo, ¬ (jl ≤ run.getD u 0 ∧ run.getD u 0 ≤ jh) → jinv (run.getD u 0) = 0)
    (hjw : (lo : ℤ) + 2 * (hi - lo : ℕ) + jl + jh + 8 ≤ lim.word)
    (hspC : CJ + lo + (hi - lo) ≤ lim.space) :
    Meets lim P p d [0, idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, c0, TJ, cap, 0, 0, 0, 0, 0, 0,
      0, 0, jl, jh] μ
      (sr2h2qcfwbsLayT (hi - lo) (sr2h2qcfwbsLbw run (jh + 1) - sr2h2qcfwbsLbw run jl))
      fun r μ' =>
      r = ((c0 + (sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run).length : ℕ) : ℤ) ∧
      (∀ u (hu : u < (sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run).length),
        μ' (TJ + c0 + u) = ((sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run)[u]).1 ∧
        μ' (TJ + cap + c0 + u) = ((sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run)[u]).2.1 ∧
        μ' (TJ + 2 * cap + c0 + u) =
          ((sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run)[u]).2.2.1 ∧
        μ' (TJ + 3 * cap + c0 + u) =
          ((sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run)[u]).2.2.2) ∧
      ∀ x, ¬ (Sr2h2qcfw2LC.Wr ⟨idx, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, c0, D1,
        D1 * nSub + D2, sr2h2qcfw2Sh MW pa pb, po, lo, hi - lo⟩
        (sr2h2qcfw2Recs jinv D1 (sr2h2qcfw2Sh MW pa pb) po run).length x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfwbsLay sr2h2qcfwbsLayT
  rw [show frame [0, (idx : ℤ), RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, c0, TJ, cap, 0, 0, 0, 0, 0, 0,
      0, 0, jl, jh] = frame (sr2h2qcfwbsLF idx RD nSub PCL PH ORIG MW CO CJ JINV c0 TJ cap 0 0 0 0 0 0
      0 0 jl jh 0 0) from (frame_append_zeros _ 2).symm]
  refine Ends.pieceThen (sr2h2qcfwbsLayHead_ends h1 h2 h3 h4 hca hcb hpa hpb hpo hlo hhi hlh hsp hsw
    hW hB2.2.2 hpaMW hpbMW) ?_ ?_
  · rintro σ rfl
    have hp0 := sr2h2qcfwbsLbw_le run jl
    have hp1 := sr2h2qcfwbsLbw_le run (jh + 1)
    have hp01 := sr2h2qcfwbsLbw_mono run hjj
    rw [hrl] at hp0 hp1
    have hmem : ∀ u < hi - lo, μ (CJ + lo + u) = ((fun u => run.getD u 0) u : ℕ) := hrun
    have hLB1 := sr2h2qcfwbsLB_meets (P := P) (d := d + 1) (p := pLB) hPB (μ := μ) (a := CJ + lo)
      (L := hi - lo) (x := jl) (A := fun u => run.getD u 0) (ans := sr2h2qcfwbsLbw run jl) hp0 hmem
      hspC hsw (fun u hu => sr2h2qcfwbsLbw_lt run jl hu)
      (fun u hu hul => sr2h2qcfwbsLbw_ge hsort jl hu (by omega)) (by push_cast; omega)
    light_call hLB1 using sr2h2qcfwbsLF with r1 μ1 ⟨hr1, hμ1⟩
    subst μ1
    have hLB2 := sr2h2qcfwbsLB_meets (P := P) (d := d + 1) (p := pLB) hPB (μ := μ) (a := CJ + lo)
      (L := hi - lo) (x := jh + 1) (A := fun u => run.getD u 0) (ans := sr2h2qcfwbsLbw run (jh + 1))
      hp1 hmem hspC hsw (fun u hu => sr2h2qcfwbsLbw_lt run (jh + 1) hu)
      (fun u hu hul => sr2h2qcfwbsLbw_ge hsort (jh + 1) hu (by omega)) (by push_cast; omega)
    light_call hLB2 using sr2h2qcfwbsLF, Nat.cast_add with r2 μ2 ⟨hr2, hμ2⟩
    subst μ2
    subst hr1 hr2
    obtain ⟨p0, hp0e⟩ : ∃ p0, p0 = sr2h2qcfwbsLbw run jl := ⟨_, rfl⟩
    obtain ⟨p1, hp1e⟩ : ∃ p1, p1 = sr2h2qcfwbsLbw run (jh + 1) := ⟨_, rfl⟩
    rw [← hp0e] at hp0 hp01 ⊢
    rw [← hp1e] at hp1 hp01 ⊢
    have hlen : ((hi - lo : ℕ) : ℤ) = (hi : ℤ) - lo := by omega
    light_set ((lo + p0 : ℕ) : ℤ) using sr2h2qcfwbsLF, Nat.cast_add
    light_set ((p1 : ℤ) - p0) using sr2h2qcfwbsLF
    have hslice : ∀ u < p1 - p0, ((run.drop p0).take (p1 - p0)).getD u 0 = run.getD (p0 + u) 0 :=
      fun u hu => sr2h2qcfwbsSlice_getD run hu (by omega)
    have hz0 : ∀ u < p0, jinv (run.getD u 0) = 0 := fun u hu => by
      refine hz u (by omega) fun h => ?_
      have := sr2h2qcfwbsLbw_lt run jl (hp0e ▸ hu)
      omega
    have hz1 : ∀ u, p1 ≤ u → u < run.length → jinv (run.getD u 0) = 0 := fun u hu hul => by
      refine hz u (by omega) fun h => ?_
      have := sr2h2qcfwbsLbw_ge hsort (jh + 1) (hp1e ▸ hu) hul
      omega
    have hRe := sr2h2qcfwbsRecs_slice (jinv := jinv) (D1 := D1) (sh := sr2h2qcfw2Sh MW pa pb)
      (pool := po) run (by omega) (by omega) hz0 hz1
    have hcs : ((p1 - p0 : ℕ) : ℤ) = (p1 : ℤ) - p0 := by omega
    have htail := sr2h2qcfwbsLay_tail (P := P) (d := d) (μ := μ) (idx := idx) (RD := RD) (nSub := nSub)
      (PCL := PCL) (PH := PH) (ORIG := ORIG) (MW := MW) (CO := CO) (CJ := CJ) (JINV := JINV)
      (c0 := c0) (TJ := TJ) (cap := cap) (D1 := D1) (q := D1 * nSub + D2)
      (sh := sr2h2qcfw2Sh MW pa pb) (pool := po) (lo := lo + p0) (len := p1 - p0) (jl := jl)
      (jh := jh) (p0 := p0) (p1 := p1) (pa := pa) (run := (run.drop p0).take (p1 - p0)) (jinv := jinv)
      (by simp only [List.length_take, List.length_drop]; omega)
      (fun u hu => by
        rw [hslice u hu, show CJ + (lo + p0) + u = CJ + lo + (p0 + u) by ring]
        exact hrun (p0 + u) (by omega))
      (fun u hu => by rw [hslice u hu]; exact hjv (p0 + u) (by omega))
      (fun u hu => by
        rw [hslice u hu, show CJ + (lo + p0) + u = CJ + lo + (p0 + u) by ring]
        exact hout (p0 + u) (by omega))
      (by omega) (by omega)
      (fun u hu => by
        rw [hslice u hu, show CJ + (lo + p0) + u = CJ + lo + (p0 + u) by ring]
        exact hspR (p0 + u) (by omega))
      hsw
      (fun u hu => by rw [hslice u hu]; exact hB (p0 + u) (by omega))
      hB2 (by
        have : ((c0 + (p1 - p0) : ℕ) : ℤ) ≤ ((c0 + (hi - lo) : ℕ) : ℤ) := by
          exact_mod_cast (by omega : c0 + (p1 - p0) ≤ c0 + (hi - lo))
        omega)
    rw [hRe] at htail
    rw [hcs] at htail
    have hfe : sr2h2qcfwbsLF idx RD nSub PCL PH ORIG MW CO CJ JINV c0 TJ cap D1 (D1 * nSub + D2)
        (sr2h2qcfw2Sh MW pa pb) po (lo + p0) ((p1 : ℤ) - p0) 0 pa jl jh p0 p1 = _ := rfl
    refine (htail.mono ?_ ?_)
    · simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]
      have := sr2h2qcfwbsLBT_nonneg (hi - lo)
      omega
    · rintro σ' ⟨h0, hrec, hfr⟩
      exact ⟨h0, hrec, hfr⟩
  · omega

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
# Part W (binary-search variant): the layer environment (`ModSr2Hub2PlanQCoreFRamWBsEnv`)

Prefix `sr2h2qcfwbs`. The environment is the old `Sr2h2qcfw2Env`. `Sr2h2qcfwbsJ e jl jh`: every cell run is sorted, `jl ≤ jh + 1`, and the inverse column map
vanishes on run entries outside `[jl, jh]`. `Sr2h2qcfw2Env.scn` = the number of run entries scanned (`Lbw (jh+1) - Lbw jl`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2h2qcfwbsJ {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) : Prop where
  hsort : ∀ idx < e.nRD, (e.run idx).Pairwise (· ≤ ·)
  hz : ∀ idx < e.nRD, ∀ j ∈ e.run idx, ¬ (jl ≤ j ∧ j ≤ jh) → e.jinv j = 0
  hjj : jl ≤ jh + 1
  hjl : jl ≤ e.n + 1
  hjh : jh ≤ e.n

/-- The scanned part of the run of layer `idx`. -/
def Sr2h2qcfw2Env.scn {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh idx : ℕ) : ℕ :=
  sr2h2qcfwbsLbw (e.run idx) (jh + 1) - sr2h2qcfwbsLbw (e.run idx) jl

section LayEnv

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfwbsLay_env {p pLB : ℕ} (hp : P[p]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB) (hd : d + 1 ≤ lim.depth) {μ : ℕ → ℤ}
    (e : Sr2h2qcfw2Env lim) (hm : e.Mem μ) {jl jh : ℕ} (hJ : Sr2h2qcfwbsJ e jl jh) {idx c0 : ℕ}
    (hidx : idx < e.nRD)
    (hcap : c0 + (e.co (e.key idx + 1) - e.co (e.key idx)) ≤ e.cap) :
    Meets lim P p d [0, idx, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ, e.JINV, c0, e.TJ,
      e.cap, 0, 0, 0, 0, 0, 0, 0, 0, jl, jh] μ
      (sr2h2qcfwbsLayT (e.co (e.key idx + 1) - e.co (e.key idx)) (e.scn jl jh idx)) fun r μ' =>
      r = ((c0 + (e.recs idx).length : ℕ) : ℤ) ∧
      (∀ u (hu : u < (e.recs idx).length),
        μ' (e.TJ + c0 + u) = ((e.recs idx)[u]).1 ∧
        μ' (e.TJ + e.cap + c0 + u) = ((e.recs idx)[u]).2.1 ∧
        μ' (e.TJ + 2 * e.cap + c0 + u) = ((e.recs idx)[u]).2.2.1 ∧
        μ' (e.TJ + 3 * e.cap + c0 + u) = ((e.recs idx)[u]).2.2.2) ∧
      ∀ x, ¬ e.Wr c0 (e.recs idx).length x → μ' x = μ x := by
  have hidx' := e.hrdB idx hidx
  obtain ⟨b1, b2, b3, b4⟩ := hidx'
  have hq := e.key_lt hidx
  have hkey : e.key idx = e.rd idx 3 * e.nSub + e.rd idx 4 := rfl
  have hR : e.rd idx 1 * e.nSub + e.rd idx 2 < e.n * e.nSub := by nlinarith
  have hco1 := e.hcoM (e.key idx) (e.key idx + 1) (by omega) (by omega)
  have hco2 := e.hcoM (e.key idx + 1) (e.n * e.nSub) (by omega) (by omega)
  have hco3 := e.hcoB
  have hca := e.hpclB _ hR
  have hcb : e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4) < e.nCls := e.hpclB _ hq
  have hpa := e.hphB _ hca
  have hpb : e.ph (e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4)) < e.MW := e.hphB _ hcb
  have hw := e.hword
  have hwnn : (0 : ℤ) ≤ ((e).n : ℤ) * (e).nSub := by positivity
  have hsp1 := e.spRD
  have hsp2 := e.spPCL
  have hsp3 := e.spPH
  have hsp4 := e.spORIG
  have hsp5 := e.spCO
  have hsp6 := e.spCJ
  have hsp7 := e.spJ
  have hsp8 := e.spW
  have hor := e.horigB _ b2
  have hlo0 : e.co (e.key idx) ≤ e.ncj := by
    have := e.hcoM (e.key idx) (e.n * e.nSub) (by omega) le_rfl; omega
  have hhi0 : e.co (e.key idx + 1) ≤ e.ncj := by omega
  have hW1 : e.rd idx 1 * e.nSub + e.rd idx 2 < e.n * e.nSub := hR
  have hshB : sr2h2qcfw2Sh e.MW (e.ph (e.pcl (e.rd idx 1 * e.nSub + e.rd idx 2)))
      (e.ph (e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4))) ≤ 2 * e.MW := by
    unfold sr2h2qcfw2Sh; split_ifs <;> omega
  have hrg : ∀ u < e.co (e.key idx + 1) - e.co (e.key idx),
      (e.run idx).getD u 0 = e.cj (e.co (e.key idx) + u) := by
    intro u hu
    simp [Sr2h2qcfw2Env.run, List.getD_eq_getElem?_getD, hu]
  have hlt : ∀ u < e.co (e.key idx + 1) - e.co (e.key idx),
      e.co (e.key idx) + u < e.ncj := fun u hu => by omega
  have hmain := sr2h2qcfwbsLay_meets (P := P) (d := d) (p := p) (pLB := pLB) hp hPB hd (μ := μ) (idx := idx)
    (RD := e.RD) (nSub := e.nSub) (PCL := e.PCL) (PH := e.PH) (ORIG := e.ORIG) (MW := e.MW)
    (CO := e.CO) (CJ := e.CJ) (JINV := e.JINV) (c0 := c0) (TJ := e.TJ) (cap := e.cap)
    (R1 := e.rd idx 1) (R2 := e.rd idx 2) (D1 := e.rd idx 3) (D2 := e.rd idx 4)
    (ca := e.pcl (e.rd idx 1 * e.nSub + e.rd idx 2)) (cb := e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4))
    (pa := e.ph (e.pcl (e.rd idx 1 * e.nSub + e.rd idx 2)))
    (pb := e.ph (e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4)))
    (po := e.orig (e.rd idx 2)) (lo := e.co (e.key idx)) (hi := e.co (e.key idx + 1))
    (run := e.run idx) (jinv := e.jinv) (jl := jl) (jh := jh)
    (hm.1 idx hidx 1 (by norm_num)) (hm.1 idx hidx 2 (by norm_num))
    (hm.1 idx hidx 3 (by norm_num)) (hm.1 idx hidx 4 (by norm_num))
    (hm.2.1 _ hR) (hm.2.1 _ hq) (hm.2.2.1 _ hca) (hm.2.2.1 _ hcb) (hm.2.2.2.1 _ b2)
    (hm.2.2.2.2.1 (e.key idx) (by omega)) (by simpa [Sr2h2qcfw2Env.key, Nat.add_assoc] using hm.2.2.2.2.1 (e.key idx + 1) (by omega))
    hco1 ?hsp e.hsw ?hW hpa hpb e.run_length ?hrun ?hjv ?hout hcap ?hspw ?hspR
    ?hB ?hB2 ?hcnt (hJ.hsort idx hidx) hJ.hjj ?hz ?hjw ?hspC
  case hsp =>
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  case hW =>
    have h1 := e.horigB _ b2
    have h3 : e.rd idx 3 * e.nSub + e.rd idx 4 < e.n * e.nSub := hq
    have h4 := e.hrdB idx hidx
    omega
  case hrun =>
    intro u hu
    rw [hrg u hu, Nat.add_assoc]
    exact hm.2.2.2.2.2.1 _ (hlt u hu)
  case hjv =>
    intro u hu
    rw [hrg u hu]
    exact hm.2.2.2.2.2.2 _ (e.hcjB _ (hlt u hu))
  case hout =>
    intro u hu
    rw [hrg u hu]
    have := e.hcjB _ (hlt u hu)
    have d1 := e.dCJ
    have d2 := e.dJ
    constructor <;> omega
  case hspw => omega
  case hspR =>
    intro u hu
    rw [hrg u hu]
    have := e.hcjB _ (hlt u hu)
    constructor <;> omega
  case hB =>
    intro u hu
    rw [hrg u hu]
    have := e.hjinvB _ (e.hcjB _ (hlt u hu))
    have : (e.jinv (e.cj (e.co (e.key idx) + u)) : ℤ) ≤ lim.word := by
      have := e.hcjB _ (hlt u hu)
      have h5 : (lim.space : ℤ) ≤ lim.word := e.hsw
      have : e.n ≤ lim.space := by omega
      omega
    exact this
  case hB2 =>
    have h5 : (lim.space : ℤ) ≤ lim.word := e.hsw
    refine ⟨by omega, ?_, by omega⟩
    have : ((sr2h2qcfw2Sh e.MW (e.ph (e.pcl (e.rd idx 1 * e.nSub + e.rd idx 2)))
      (e.ph (e.pcl (e.rd idx 3 * e.nSub + e.rd idx 4))) : ℕ) : ℤ) ≤ ((2 * e.MW : ℕ) : ℤ) := by
      exact_mod_cast hshB
    omega
  case hcnt =>
    have h5 : (lim.space : ℤ) ≤ lim.word := e.hsw
    have : ((c0 + (e.co (e.key idx + 1) - e.co (e.key idx)) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (by omega : c0 + (e.co (e.key idx + 1) - e.co (e.key idx)) ≤ lim.space)
    omega
  case hz =>
    intro u hu hnot
    exact hJ.hz idx hidx _ (by
      rw [hrg u hu]
      unfold Sr2h2qcfw2Env.run
      exact List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩) (by rw [hrg u hu] at hnot ⊢; exact hnot)
  case hjw =>
    have h5 : (lim.space : ℤ) ≤ lim.word := e.hsw
    have hw := e.hword
    have hwnn : (0 : ℤ) ≤ ((e).n : ℤ) * (e).nSub := by positivity
    have := hJ.hjl; have := hJ.hjh
    have h6 : ((e.co (e.key idx + 1) - e.co (e.key idx) : ℕ) : ℤ) ≤ e.ncj := by
      exact_mod_cast (by omega : e.co (e.key idx + 1) - e.co (e.key idx) ≤ e.ncj)
    omega
  case hspC => omega
  exact hmain

end LayEnv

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
# Hub planner core, stage F RAM, part W: the rows of a piece (`ModSr2Hub2PlanQCoreFRamWRows`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Rows pLay` (args `[_, R, PRW0, LAY, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, cnt]`, `cnt = 0`):
for every row `r < R` (3-word record `(v, layLo, layCnt)` at `PRW0 + 3 r`) it reads its record, stores the running count at `TJ + 4 cap + r`
(temporary `INC_OFF`), then calls `sr2h2qcfw2Lay` for the layers `LAY[layLo .. layLo + layCnt)`. At the end `TJ + 4 cap + R`
holds the total count, which is returned.
-/

namespace APSPResearch.Modular.SharedRows

open Light



namespace Sr2h2qcfw2Env

variable {lim : Limits} (e : Sr2h2qcfw2Env lim)


theorem recs_length_le (idx : ℕ) : (e.recs idx).length ≤ (e.run idx).length := by
  unfold recs sr2h2qcfw2Recs
  exact List.length_filterMap_le _ _

end Sr2h2qcfw2Env

/-- The state of the temporary region: records `A`, offsets `offs i` (`i < k`), memory facts, frame. -/
def sr2h2qcfw2St {lim : Limits} (e : Sr2h2qcfw2Env lim) (μ0 μ : ℕ → ℤ) (A : List (ℕ × ℕ × ℕ × ℕ))
    (k : ℕ) (offs : ℕ → ℕ) : Prop :=
  e.Mem μ ∧
  (∀ u (hu : u < A.length), μ (e.TJ + u) = (A[u]).1 ∧ μ (e.TJ + e.cap + u) = (A[u]).2.1 ∧
      μ (e.TJ + 2 * e.cap + u) = (A[u]).2.2.1 ∧ μ (e.TJ + 3 * e.cap + u) = (A[u]).2.2.2) ∧
  (∀ i < k, μ (e.TJ + 4 * e.cap + i) = offs i) ∧
  ∀ x, (x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x) → μ x = μ0 x

theorem sr2h2qcfw2St_step {lim : Limits} {e : Sr2h2qcfw2Env lim} {μ0 μ μ' : ℕ → ℤ}
    {A : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ} {offs : ℕ → ℕ} {l : ℕ}
    (hst : sr2h2qcfw2St e μ0 μ A k offs)
    (hcap : A.length + (e.recs l).length ≤ e.cap)
    (hrec : ∀ u (hu : u < (e.recs l).length),
        μ' (e.TJ + A.length + u) = ((e.recs l)[u]).1 ∧
        μ' (e.TJ + e.cap + A.length + u) = ((e.recs l)[u]).2.1 ∧
        μ' (e.TJ + 2 * e.cap + A.length + u) = ((e.recs l)[u]).2.2.1 ∧
        μ' (e.TJ + 3 * e.cap + A.length + u) = ((e.recs l)[u]).2.2.2)
    (hfr : ∀ x, ¬ e.Wr A.length (e.recs l).length x → μ' x = μ x) :
    sr2h2qcfw2St e μ0 μ' (A ++ e.recs l) k offs := by
  obtain ⟨hm, hA, hk, h0⟩ := hst
  have hag : ∀ x, (x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x) → μ' x = μ x := fun x hx =>
    hfr x (by unfold Sr2h2qcfw2Env.Wr; omega)
  refine ⟨hm.transfer hag, fun u hu => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · rw [List.length_append] at hu
    by_cases hu' : u < A.length
    · rw [List.getElem_append_left hu']
      obtain ⟨a1, a2, a3, a4⟩ := hA u hu'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfr _ (by unfold Sr2h2qcfw2Env.Wr; omega)]; exact a1
      · rw [hfr _ (by unfold Sr2h2qcfw2Env.Wr; omega)]; exact a2
      · rw [hfr _ (by unfold Sr2h2qcfw2Env.Wr; omega)]; exact a3
      · rw [hfr _ (by unfold Sr2h2qcfw2Env.Wr; omega)]; exact a4
    · obtain ⟨u', rfl⟩ : ∃ u', u = A.length + u' := ⟨u - A.length, by omega⟩
      rw [List.getElem_append_right (by omega)]
      have hu2 : u' < (e.recs l).length := by omega
      obtain ⟨a1, a2, a3, a4⟩ := hrec u' hu2
      simp only [Nat.add_sub_cancel_left]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show e.TJ + (A.length + u') = e.TJ + A.length + u' by ring]; exact a1
      · rw [show e.TJ + e.cap + (A.length + u') = e.TJ + e.cap + A.length + u' by ring]; exact a2
      · rw [show e.TJ + 2 * e.cap + (A.length + u') = e.TJ + 2 * e.cap + A.length + u' by ring]
        exact a3
      · rw [show e.TJ + 3 * e.cap + (A.length + u') = e.TJ + 3 * e.cap + A.length + u' by ring]
        exact a4
  · rw [hfr _ (by unfold Sr2h2qcfw2Env.Wr; omega)]; exact hk i hi
  · rw [hag x hx]; exact h0 x hx


variable {lim : Limits} {P : Program} {d : ℕ}


/-- The time of the layers of a row. -/
def sr2h2qcfw2InnerT {lim : Limits} (e : Sr2h2qcfw2Env lim) (lays : ℕ → ℕ) (c : ℕ) : ℕ :=
  ∑ m ∈ Finset.range c, (sr2h2qcfw2LayT (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) + 70) + 20



/-- Static facts about the row tables. `LS r` = layer indices of row `r`, `lo r` = its start in `LAY`. -/
structure Sr2h2qcfw2RowsH {lim : Limits} (e : Sr2h2qcfw2Env lim) (μ0 : ℕ → ℤ)
    (R PRW0 LAY : ℕ) (LS : ℕ → List ℕ) (lo : ℕ → ℕ) : Prop where
  hR : R + 1 ≤ e.cap
  hspP : PRW0 + 3 * R + 3 ≤ lim.space
  hPo : ∀ x, PRW0 ≤ x → x < PRW0 + 3 * R + 3 → x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x
  hlo : ∀ r < R, μ0 (PRW0 + 3 * r + 1) = lo r
  hcn : ∀ r < R, μ0 (PRW0 + 3 * r + 2) = (LS r).length
  hlay : ∀ r < R, ∀ m < (LS r).length, μ0 (LAY + lo r + m) = (LS r).getD m 0 ∧
    (LAY + lo r + m < e.TJ ∨ e.TJ + 5 * e.cap ≤ LAY + lo r + m) ∧ LAY + lo r + m < lim.space ∧
    (LS r).getD m 0 < e.nRD
  hcw : ∀ r < R, (LS r).length ≤ lim.space
  hlo_le : ∀ r < R, lo r ≤ lim.space

/-- The layers of the rows before `r`. -/
def sr2h2qcfw2Fl (LS : ℕ → List ℕ) (r : ℕ) : List ℕ := (List.range r).flatMap LS

theorem sr2h2qcfw2Fl_succ (LS : ℕ → List ℕ) (r : ℕ) :
    sr2h2qcfw2Fl LS (r + 1) = sr2h2qcfw2Fl LS r ++ LS r := by
  simp [sr2h2qcfw2Fl, List.range_succ]

theorem sr2h2qcfw2St_store {lim : Limits} {e : Sr2h2qcfw2Env lim} {μ0 μ : ℕ → ℤ}
    {A : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ} {offs : ℕ → ℕ}
    (hst : sr2h2qcfw2St e μ0 μ A k offs) (hA : A.length ≤ e.cap) (hk : k < e.cap)
    (ho : offs k = A.length) :
    sr2h2qcfw2St e μ0 (Function.update μ (e.TJ + 4 * e.cap + k) (A.length : ℤ)) A (k + 1) offs := by
  obtain ⟨hm, hr, hq, h0⟩ := hst
  have hag : ∀ x, (x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x) →
      Function.update μ (e.TJ + 4 * e.cap + k) (A.length : ℤ) x = μ x := fun x hx =>
    Function.update_of_ne (by omega) _ _
  refine ⟨hm.transfer hag, fun u hu => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hr u hu
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | (rw [Function.update_of_ne (by omega)]; assumption)
  · by_cases hik : i = k
    · subst hik; rw [Function.update_self, ho]
    · rw [Function.update_of_ne (by omega)]; exact hq i (by omega)
  · rw [hag x hx]; exact h0 x hx


/-- Offsets: the number of records before row `i`. -/
def sr2h2qcfw2Offs {lim : Limits} (e : Sr2h2qcfw2Env lim) (LS : ℕ → List ℕ) (i : ℕ) : ℕ :=
  ((sr2h2qcfw2Fl LS i).flatMap e.recs).length


/-- The time of one row. -/
def sr2h2qcfw2RowT {lim : Limits} (e : Sr2h2qcfw2Env lim) (LS : ℕ → List ℕ) (r : ℕ) : ℕ :=
  sr2h2qcfw2InnerT e (fun m => (LS r).getD m 0) (LS r).length + 300








/-- The time of the rows procedure. -/
def sr2h2qcfw2RowsT {lim : Limits} (e : Sr2h2qcfw2Env lim) (LS : ℕ → List ℕ) (R : ℕ) : ℕ :=
  ∑ j ∈ Finset.range R, (sr2h2qcfw2RowT e LS j + 8) + 200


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
# Part W (binary-search variant): the rows of a piece (`ModSr2Hub2PlanQCoreFRamWBsRows`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsRows pLay` (args `[_, R, PRW0, LAY, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, 0, 0, 0, 0, 0, jl, jh]`, i.e. the old
arguments, then locals `16..19` zero, then `jl`, `jh` at locals `20`, `21`): as `sr2h2qcfw2Rows`, but calls `sr2h2qcfwbsLay` (with `jl`, `jh`).
The time is `sr2h2qcfwbsRowsT e jl jh LS R`, using the scanned counts `e.scn jl jh` instead of the run lengths.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `16` row, `17` layLo, `18` layCnt, `19` layer position; `15` count (call result); `20` jl, `21` jh. -/
def sr2h2qcfwbsRows (pLay : ℕ) : Stmt :=
  Stmt.for 16 (v 1) (
    (.set 17 (M (v 2 +' k 3 *' v 16 +' k 1)) ;;
      .set 18 (M (v 2 +' k 3 *' v 16 +' k 2)) ;;
      .store (v 13 +' v 14 *' k 4 +' v 16) (v 15)) ;;
    Stmt.for 19 (v 18) (.call pLay [k 0, M (v 3 +' v 17 +' v 19), v 4, v 5, v 6, v 7, v 8, v 9, v 10,
      v 11, v 12, v 15, v 13, v 14, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, v 20, v 21] 15)) ;;
  .store (v 13 +' v 14 *' k 4 +' v 1) (v 15) ;;
  .set 0 (v 15)

/-- The frame. -/
def sr2h2qcfwbsRF (R PRW0 LAY RD nSub PCL PH ORIG MW CO CJ JINV TJ cap cnt r lo c m jl jh : ℤ) : List ℤ :=
  [0, R, PRW0, LAY, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, cnt, r, lo, c, m, jl, jh]

/-- The frame of the row procedure. -/
def Sr2h2qcfw2Env.rfb {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh R PRW0 LAY : ℕ)
    (cnt r lo c m : ℤ) : List ℤ :=
  sr2h2qcfwbsRF R PRW0 LAY e.RD e.nSub e.PCL e.PH e.ORIG e.MW e.CO e.CJ e.JINV e.TJ e.cap cnt r lo c m jl jh

variable {lim : Limits} {P : Program} {d : ℕ} {jl jh : ℕ}

/-- Inner loop invariant: the first `m` layers of the current row are done. -/
def sr2h2qcfwbsInnerInv {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (μ0 : ℕ → ℤ) (R PRW0 LAY : ℕ)
    (kk : ℕ) (offs : ℕ → ℕ) (Pm : ℕ → List ℕ) (r lo c : ℕ) (m : ℕ) (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame (e.rfb jl jh R PRW0 LAY (((Pm m).flatMap e.recs).length : ℕ) r lo c m), μc⟩ ∧
    sr2h2qcfw2St e μ0 μc ((Pm m).flatMap e.recs) kk offs


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfwbsRows_inner_round {pLay pLB : ℕ} (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hd : d + 2 ≤ lim.depth) {e : Sr2h2qcfw2Env lim} (hJ : Sr2h2qcfwbsJ e jl jh) {μ0 : ℕ → ℤ} {R PRW0 LAY kk : ℕ}
    {offs : ℕ → ℕ} (Pm : ℕ → List ℕ) (lays : ℕ → ℕ) {r lo c m : ℕ} {σ : State}
    (hlay : lays m < e.nRD) (hPm : Pm (m + 1) = Pm m ++ [lays m])
    (hLAYv : μ0 (LAY + lo + m) = lays m)
    (hLAYo : LAY + lo + m < e.TJ ∨ e.TJ + 5 * e.cap ≤ LAY + lo + m)
    (hLAYs : LAY + lo + m < lim.space)
    (hcap : ((Pm m).flatMap e.recs).length + (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) ≤
      e.cap)
    (h : sr2h2qcfwbsInnerInv e jl jh μ0 R PRW0 LAY kk offs Pm r lo c m σ) :
    Ends lim P d (.call pLay [k 0, M (v 3 +' v 17 +' v 19), v 4, v 5, v 6, v 7, v 8, v 9, v 10,
      v 11, v 12, v 15, v 13, v 14, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, v 20, v 21] 15) σ
      (sr2h2qcfwbsLayT (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) (e.scn jl jh (lays m)) + 50) fun σ' =>
      σ'.loc 19 = ↑m ∧ sr2h2qcfwbsInnerInv e jl jh μ0 R PRW0 LAY kk offs Pm r lo c (m + 1)
        { loc := Function.update σ'.loc 19 (↑m + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, hst⟩ := h
  have hlc : μc (LAY + lo + m) = lays m := by
    rw [hst.2.2.2 _ hLAYo]; exact hLAYv
  have hl' : μc (((LAY : ℤ) + lo + m).toNat) = lays m := by
    have : ((LAY : ℤ) + lo + m).toNat = LAY + lo + m := by omega
    rw [this]; exact hlc
  have hsw := e.hsw
  have hcnt : (((Pm m).flatMap e.recs).length : ℤ) ≤ lim.word := by
    have : ((Pm m).flatMap e.recs).length ≤ e.cap := by omega
    have : (e.cap : ℤ) ≤ lim.space := by exact_mod_cast (by have := e.spW; omega : e.cap ≤ lim.space)
    omega
  light_call (sr2h2qcfwbsLay_env (d := d + 1) (p := pLay) (pLB := pLB) hL hPB (by omega) e hst.1 hJ (idx := lays m)
    (c0 := ((Pm m).flatMap e.recs).length) hlay hcap) using hl', Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF with r' μ' ⟨hr, hrec, hfr⟩
  have hcap' : ((Pm m).flatMap e.recs).length + (e.recs (lays m)).length ≤ e.cap := by
    have := e.recs_length_le (lays m)
    have h2 : (e.run (lays m)).length = e.co (e.key (lays m) + 1) - e.co (e.key (lays m)) :=
      e.run_length
    omega
  have hst' := sr2h2qcfw2St_step hst hcap' hrec hfr
  have hP : (Pm (m + 1)).flatMap e.recs = (Pm m).flatMap e.recs ++ e.recs (lays m) := by
    rw [hPm]; simp [List.flatMap_append]
  refine ⟨by simp [setLocal, frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF], μ', ?_, ?_⟩
  · rw [hP]
    simp only [hr, List.length_append]
    rw [update_frame_setLocal]
    simp [setLocal, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  · rw [hP]; exact hst'

/-- The time of the layers of a row. -/
def sr2h2qcfwbsInnerT {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (lays : ℕ → ℕ) (c : ℕ) : ℕ :=
  ∑ m ∈ Finset.range c, (sr2h2qcfwbsLayT (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) (e.scn jl jh (lays m)) + 70) + 20

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfwbsRows_inner_loop {pLay pLB : ℕ} (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hd : d + 2 ≤ lim.depth) {e : Sr2h2qcfw2Env lim} (hJ : Sr2h2qcfwbsJ e jl jh) {μ0 : ℕ → ℤ} {R PRW0 LAY kk : ℕ}
    {offs : ℕ → ℕ} (Pm : ℕ → List ℕ) (lays : ℕ → ℕ) {r lo c : ℕ} {σ : State}
    (hlay : ∀ m < c, lays m < e.nRD) (hPm : ∀ m < c, Pm (m + 1) = Pm m ++ [lays m])
    (hLAYv : ∀ m < c, μ0 (LAY + lo + m) = lays m)
    (hLAYo : ∀ m < c, LAY + lo + m < e.TJ ∨ e.TJ + 5 * e.cap ≤ LAY + lo + m)
    (hLAYs : ∀ m < c, LAY + lo + m < lim.space)
    (hcap : ∀ m < c, ((Pm m).flatMap e.recs).length +
      (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) ≤ e.cap)
    (hcw : (c : ℤ) ≤ lim.word)
    (h0 : ∃ (μc : ℕ → ℤ) (q : ℤ), σ = ⟨frame (e.rfb jl jh R PRW0 LAY (((Pm 0).flatMap e.recs).length : ℕ)
      r lo c q), μc⟩ ∧ sr2h2qcfw2St e μ0 μc ((Pm 0).flatMap e.recs) kk offs) :
    Ends lim P d (Stmt.for 19 (v 18) (.call pLay [k 0, M (v 3 +' v 17 +' v 19), v 4, v 5, v 6, v 7,
      v 8, v 9, v 10, v 11, v 12, v 15, v 13, v 14, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, v 20, v 21] 15)) σ (sr2h2qcfwbsInnerT e jl jh lays c)
      (sr2h2qcfwbsInnerInv e jl jh μ0 R PRW0 LAY kk offs Pm r lo c c) := by
  obtain ⟨μc, q, rfl, hst⟩ := h0
  refine Ends.forVar (lim := lim) (P := P) (d := d) (i := 19) (hi := v 18)
    (T := sr2h2qcfwbsInnerT e jl jh lays c)
    (Q := sr2h2qcfwbsInnerInv e jl jh μ0 R PRW0 LAY kk offs Pm r lo c c)
    (sr2h2qcfwbsInnerInv e jl jh μ0 R PRW0 LAY kk offs Pm r lo c) c
    (fun m => sr2h2qcfwbsLayT (e.co (e.key (lays m) + 1) - e.co (e.key (lays m))) (e.scn jl jh (lays m)) + 50)
    ?s ?r ?d ?b hcw ?t
  case s =>
    refine ⟨μc, ?_, hst⟩
    rw [update_frame_setLocal]
    simp [setLocal, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfwbsRows_inner_round hL hPB hd hJ Pm lays (hlay j hj) (hPm j hj) (hLAYv j hj) (hLAYo j hj)
      (hLAYs j hj) (hcap j hj) hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, rfl, -⟩
    have hcw' := hcw
    constructor
    · simp [Expr.Safe, frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
    · simp [frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  case t =>
    have h1 : ∀ j ∈ Finset.range c, (v 18).cost + (sr2h2qcfwbsLayT (e.co (e.key (lays j) + 1) - e.co (e.key (lays j))) (e.scn jl jh (lays j)) + 50) + 7 ≤ sr2h2qcfwbsLayT (e.co (e.key (lays j) + 1) - e.co (e.key (lays j))) (e.scn jl jh (lays j)) + 70 := by
      intro j _; simp [Expr.cost]; omega
    have := Finset.sum_le_sum h1
    simp only [Expr.cost] at this ⊢
    unfold sr2h2qcfwbsInnerT
    omega



/-- Outer loop invariant: rows `< k` are done. -/
def sr2h2qcfwbsOuterInv {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (μ0 : ℕ → ℤ) (R PRW0 LAY : ℕ)
    (LS : ℕ → List ℕ) (k : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (lo c m : ℤ), σ = ⟨frame (e.rfb jl jh R PRW0 LAY
      ((((sr2h2qcfw2Fl LS k).flatMap e.recs).length : ℕ) : ℤ) k lo c m), μc⟩ ∧
    sr2h2qcfw2St e μ0 μc ((sr2h2qcfw2Fl LS k).flatMap e.recs) k (sr2h2qcfw2Offs e LS)

/-- The time of one row. -/
def sr2h2qcfwbsRowT {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (LS : ℕ → List ℕ) (r : ℕ) : ℕ :=
  sr2h2qcfwbsInnerT e jl jh (fun m => (LS r).getD m 0) (LS r).length + 300

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsRows_pre {e : Sr2h2qcfw2Env lim} {μ0 : ℕ → ℤ} {R PRW0 LAY : ℕ}
    {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ0 R PRW0 LAY LS lo)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap)
    {kr : ℕ} {μc : ℕ → ℤ} {lo0 c0 m0 : ℤ} (hk : kr < R)
    (hm : e.Mem μc)
    (hr1 : ∀ (u : ℕ) (hu : u < ((sr2h2qcfw2Fl LS kr).flatMap e.recs).length),
      μc (e.TJ + u) = ((sr2h2qcfw2Fl LS kr).flatMap e.recs)[u].1 ∧
      μc (e.TJ + e.cap + u) = ((sr2h2qcfw2Fl LS kr).flatMap e.recs)[u].2.1 ∧
      μc (e.TJ + 2 * e.cap + u) = ((sr2h2qcfw2Fl LS kr).flatMap e.recs)[u].2.2.1 ∧
      μc (e.TJ + 3 * e.cap + u) = ((sr2h2qcfw2Fl LS kr).flatMap e.recs)[u].2.2.2)
    (hr2 : ∀ i < kr, μc (e.TJ + 4 * e.cap + i) = (sr2h2qcfw2Offs e LS i : ℕ))
    (hr3 : ∀ (x : ℕ), x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x → μc x = μ0 x) :
    Ends lim P d (.set 17 (M (v 2 +' k 3 *' v 16 +' k 1)) ;;
      .set 18 (M (v 2 +' k 3 *' v 16 +' k 2)) ;;
      .store (v 13 +' v 14 *' k 4 +' v 16) (v 15))
      ⟨frame (e.rfb jl jh R PRW0 LAY (((sr2h2qcfw2Fl LS kr).flatMap e.recs).length : ℕ) kr lo0 c0 m0), μc⟩
      200 fun σ' => ∃ μ1 : ℕ → ℤ, σ' = ⟨frame (e.rfb jl jh R PRW0 LAY
        (((sr2h2qcfw2Fl LS kr).flatMap e.recs).length : ℕ) kr (lo kr) (LS kr).length m0), μ1⟩ ∧
        sr2h2qcfw2St e μ0 μ1 ((sr2h2qcfw2Fl LS kr).flatMap e.recs) (kr + 1) (sr2h2qcfw2Offs e LS) := by
  have hσ16 : True := trivial
  have hsw := e.hsw
  have hspW := e.spW
  have hspP := H.hspP
  have hlo' : μc (PRW0 + 3 * kr + 1) = lo kr := by
    rw [hr3 _ (H.hPo _ (by omega) (by omega)), H.hlo kr hk]
  have hcn' : μc (PRW0 + 3 * kr + 2) = (LS kr).length := by
    rw [hr3 _ (H.hPo _ (by omega) (by omega)), H.hcn kr hk]
  have hlo'T : μc (((PRW0 : ℤ) + 3 * kr + 1).toNat) = lo kr := by
    have : ((PRW0 : ℤ) + 3 * kr + 1).toNat = PRW0 + 3 * kr + 1 := by omega
    rw [this]; exact hlo'
  have hcn'T : μc (((PRW0 : ℤ) + 3 * kr + 2).toNat) = (LS kr).length := by
    have : ((PRW0 : ℤ) + 3 * kr + 2).toNat = PRW0 + 3 * kr + 2 := by omega
    rw [this]; exact hcn'
  have hlole := H.hlo_le kr hk
  have hcwe := H.hcw kr hk
  have hAc := hAcap kr hk.le
  have hRc := H.hR
  obtain ⟨cn, hcn⟩ : ∃ cn, ((sr2h2qcfw2Fl LS kr).flatMap e.recs).length = cn := ⟨_, rfl⟩
  rw [hcn] at hAc
  rw [hcn]
  have hl16 : ((e.rfb jl jh R PRW0 LAY (cn : ℤ) (kr : ℤ) lo0 c0 m0)[16]?.getD (0 : ℤ)) = (kr : ℤ) := by
    simp [Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  light_set (lo kr : ℤ) using hlo'T, hlo', hl16, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF
  light_set ((LS kr).length : ℤ) using hcn'T, hcn', hl16, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF
  light_store (e.TJ + 4 * e.cap + kr) (cn : ℤ)
    using hl16, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF
  refine ⟨_, rfl, ?_⟩
  have := sr2h2qcfw2St_store (offs := sr2h2qcfw2Offs e LS) ⟨hm, hr1, hr2, hr3⟩ (by omega) (by omega) (by simp [sr2h2qcfw2Offs, hcn])
  rw [hcn] at this
  exact this



set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsRows_round {pLay pLB : ℕ} (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hd : d + 2 ≤ lim.depth) {e : Sr2h2qcfw2Env lim} (hJ : Sr2h2qcfwbsJ e jl jh) {μ0 : ℕ → ℤ} {R PRW0 LAY : ℕ}
    {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ0 R PRW0 LAY LS lo)
    (hcapP : ∀ r < R, ∀ m < (LS r).length,
      ((sr2h2qcfw2Fl LS r ++ (LS r).take m).flatMap e.recs).length +
        (e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0))) ≤ e.cap)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap)
    {kr : ℕ} {σ : State} (hk : kr < R) (hσ : σ.loc 16 = kr)
    (h : sr2h2qcfwbsOuterInv e jl jh μ0 R PRW0 LAY LS kr σ) :
    Ends lim P d ((.set 17 (M (v 2 +' k 3 *' v 16 +' k 1)) ;;
      .set 18 (M (v 2 +' k 3 *' v 16 +' k 2)) ;;
      .store (v 13 +' v 14 *' k 4 +' v 16) (v 15)) ;;
      Stmt.for 19 (v 18) (.call pLay [k 0, M (v 3 +' v 17 +' v 19), v 4, v 5, v 6, v 7, v 8, v 9,
        v 10, v 11, v 12, v 15, v 13, v 14, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, v 20, v 21] 15)) σ (sr2h2qcfwbsRowT e jl jh LS kr) fun σ' =>
      σ'.loc 16 = kr ∧ sr2h2qcfwbsOuterInv e jl jh μ0 R PRW0 LAY LS (kr + 1)
        { loc := Function.update σ'.loc 16 ((kr : ℤ) + 1), mem := σ'.mem } := by
  obtain ⟨μc, lo0, c0, m0, rfl, hst⟩ := h
  obtain ⟨hm, hr1, hr2, hr3⟩ := hst
  have hpre := sr2h2qcfwbsRows_pre (P := P) (d := d) (jl := jl) (jh := jh) H hAcap (lo0 := lo0) (c0 := c0) (m0 := m0) hk hm hr1 hr2 hr3
  refine Ends.pieceThen hpre ?_ (by unfold sr2h2qcfwbsRowT; omega)
  rintro σ1 ⟨μ1, rfl, hst1⟩
  have hlays : ∀ m < (LS kr).length, ((LS kr).getD m 0) < e.nRD := fun m hm' =>
    (H.hlay kr hk m hm').2.2.2
  have hloop := sr2h2qcfwbsRows_inner_loop (P := P) (d := d) (e := e) (μ0 := μ0) (R := R)
    (PRW0 := PRW0) (LAY := LAY) (kk := kr + 1) (offs := sr2h2qcfw2Offs e LS)
    (r := kr) (lo := lo kr) (c := (LS kr).length)
    (σ := ⟨frame (e.rfb jl jh R PRW0 LAY (((sr2h2qcfw2Fl LS kr).flatMap e.recs).length : ℕ) kr (lo kr)
      (LS kr).length m0), μ1⟩) hL hPB hd hJ
    (fun m => sr2h2qcfw2Fl LS kr ++ (LS kr).take m) (fun m => (LS kr).getD m 0)
    (fun m hm' => hlays m hm') ?hPm ?hv ?ho ?hs ?hc ?hcw ?h0
  case hPm =>
    intro m hm'
    rw [List.take_add_one, List.getElem?_eq_getElem hm', ← List.append_assoc]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
  case hv => intro m hm'; exact (H.hlay kr hk m hm').1
  case ho => intro m hm'; exact (H.hlay kr hk m hm').2.1
  case hs => intro m hm'; exact (H.hlay kr hk m hm').2.2.1
  case hc => intro m hm'; simpa using hcapP kr hk m hm'
  case hcw => have := H.hcw kr hk; have := e.hsw; omega
  case h0 =>
    refine ⟨μ1, m0, by simp, ?_⟩
    simpa using hst1
  refine hloop.mono (by unfold sr2h2qcfwbsRowT; omega) ?_
  rintro σ' ⟨μ2, hσ', hst2⟩
  have hfl : sr2h2qcfw2Fl LS kr ++ (LS kr).take (LS kr).length = sr2h2qcfw2Fl LS (kr + 1) := by
    rw [sr2h2qcfw2Fl_succ, List.take_length]
  simp only [hfl] at hσ' hst2
  subst hσ'
  refine ⟨by simp [frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF], μ2, (lo kr : ℤ), (LS kr).length, (LS kr).length, ?_, ?_⟩
  · rw [update_frame_setLocal]
    simp [setLocal, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  · exact hst2


set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsRows_tail {e : Sr2h2qcfw2Env lim} {μ0 : ℕ → ℤ} {R PRW0 LAY : ℕ}
    {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ0 R PRW0 LAY LS lo)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap)
    {σ : State} (h : sr2h2qcfwbsOuterInv e jl jh μ0 R PRW0 LAY LS R σ) :
    Ends lim P d (.store (v 13 +' v 14 *' k 4 +' v 1) (v 15) ;; .set 0 (v 15)) σ 100 fun σ' =>
      σ'.loc 0 = (((sr2h2qcfw2Fl LS R).flatMap e.recs).length : ℕ) ∧
      ∃ μ1, σ'.mem = μ1 ∧
        sr2h2qcfw2St e μ0 μ1 ((sr2h2qcfw2Fl LS R).flatMap e.recs) (R + 1) (sr2h2qcfw2Offs e LS) := by
  obtain ⟨μc, lo0, c0, m0, rfl, hm, hr1, hr2, hr3⟩ := h
  have hsw := e.hsw
  have hspW := e.spW
  have hRc := H.hR
  have hAc := hAcap R le_rfl
  have hst := sr2h2qcfw2St_store (offs := sr2h2qcfw2Offs e LS)
    ⟨hm, hr1, hr2, hr3⟩ hAc (by omega) (by simp [sr2h2qcfw2Offs])
  obtain ⟨cn, hcn⟩ : ∃ cn, ((sr2h2qcfw2Fl LS R).flatMap e.recs).length = cn := ⟨_, rfl⟩
  rw [hcn] at hAc hst ⊢
  have hl1 : ((e.rfb jl jh R PRW0 LAY (cn : ℤ) (R : ℤ) lo0 c0 m0)[1]?.getD (0 : ℤ)) = (R : ℤ) := by
    simp [Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  light_store (e.TJ + 4 * e.cap + R) (cn : ℤ) using hl1, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF
  light_set (cn : ℤ) using Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF
  refine ⟨by simp [setLocal, frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF], _, rfl, ?_⟩
  exact hst


/-- The time of the rows procedure. -/
def sr2h2qcfwbsRowsT {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (LS : ℕ → List ℕ) (R : ℕ) : ℕ :=
  ∑ j ∈ Finset.range R, (sr2h2qcfwbsRowT e jl jh LS j + 8) + 200

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsRows_meets {p pLay pLB : ℕ} (hp : P[p]? = some (sr2h2qcfwbsRows pLay))
    (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB) (hd : d + 2 ≤ lim.depth)
    {e : Sr2h2qcfw2Env lim} (hJ : Sr2h2qcfwbsJ e jl jh) {μ : ℕ → ℤ} (hm : e.Mem μ) {R PRW0 LAY : ℕ}
    {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ R PRW0 LAY LS lo)
    (hcapP : ∀ r < R, ∀ m < (LS r).length,
      ((sr2h2qcfw2Fl LS r ++ (LS r).take m).flatMap e.recs).length +
        (e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0))) ≤ e.cap)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap) :
    Meets lim P p d [0, R, PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ, e.JINV,
      e.TJ, e.cap, 0, 0, 0, 0, 0, jl, jh] μ (sr2h2qcfwbsRowsT e jl jh LS R) fun r μ' =>
      r = (((sr2h2qcfw2Fl LS R).flatMap e.recs).length : ℕ) ∧
        sr2h2qcfw2St e μ μ' ((sr2h2qcfw2Fl LS R).flatMap e.recs) (R + 1) (sr2h2qcfw2Offs e LS) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfwbsRows
  rw [show frame [0, (R : ℤ), PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ,
      e.JINV, e.TJ, e.cap, 0, 0, 0, 0, 0, jl, jh] = frame (e.rfb jl jh R PRW0 LAY (0 : ℤ) 0 0 0 0) from rfl]
  have hsw := e.hsw
  have hRc := H.hR
  have hspW := e.spW
  refine Ends.pieceThen (T₁ := ∑ j ∈ Finset.range R, (sr2h2qcfwbsRowT e jl jh LS j + 8) + 6) (T := sr2h2qcfwbsRowsT e jl jh LS R)
    (Ends.forVar (i := 16) (hi := v 1) (lim := lim) (P := P) (d := d)
      (Q := sr2h2qcfwbsOuterInv e jl jh μ R PRW0 LAY LS R) (sr2h2qcfwbsOuterInv e jl jh μ R PRW0 LAY LS) R (fun j => sr2h2qcfwbsRowT e jl jh LS j)
      ?s ?r ?d ?b (by omega) ?t) ?post (by unfold sr2h2qcfwbsRowsT; omega)
  case s =>
    refine ⟨μ, 0, 0, 0, ?_, ?_⟩
    · rw [update_frame_setLocal]
      simp [setLocal, sr2h2qcfw2Fl, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
    · simp [sr2h2qcfw2Fl]
      exact ⟨hm, fun u hu => absurd hu (by simp), fun i hi => absurd hi (by omega), fun x _ => rfl⟩
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfwbsRows_round hL hPB hd hJ H hcapP hAcap hj hl hI
  case d => intro σ hσ hI; exact hI
  case b =>
    rintro j σ hj hl ⟨μc, lo0, c0, m0, rfl, -⟩
    constructor
    · simp [Expr.Safe, frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
    · simp [frame, Sr2h2qcfw2Env.rfb, sr2h2qcfwbsRF]
  case t =>
    simp only [Expr.cost]
    have : ∀ j ∈ Finset.range R, 1 + sr2h2qcfwbsRowT e jl jh LS j + 7 = sr2h2qcfwbsRowT e jl jh LS j + 8 := by
      intro j _; omega
    rw [Finset.sum_congr rfl this]
  case post =>
    intro σ hσ
    exact (sr2h2qcfwbsRows_tail H hAcap hσ).mono (by unfold sr2h2qcfwbsRowsT; omega) (fun σ' ⟨h1, μ1, h2, h3⟩ => by
      subst h2; exact ⟨h1, h3⟩)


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
# Hub planner core, stage F RAM, part W: one incidence pass (`ModSr2Hub2PlanQCoreFRamWIncPass`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2IncPass pJ pRows` (args `[R, PRW0, LAY, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, CSRC, J]`):
installs the inverse column map from the `J` names `CW[CSRC + 6 u]` (`JSet`, `fl = 1`), runs the rows loop (`Rows`), clears the map again
(`JSet`, `fl = 0`), and returns the number of records. Post: the records and offsets in the temporary region, memory unchanged outside it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory facts of the arrays other than `JINV`. -/
def Sr2h2qcfw2Env.MemB {lim : Limits} (e : Sr2h2qcfw2Env lim) (μ : ℕ → ℤ) : Prop :=
  (∀ i < e.nRD, ∀ f < 6, μ (e.RD + 6 * i + f) = e.rd i f) ∧
    (∀ w < e.n * e.nSub, μ (e.PCL + w) = e.pcl w) ∧
    (∀ c < e.nCls, μ (e.PH + c) = e.ph c) ∧
    (∀ a < e.nSub, μ (e.ORIG + a) = e.orig a) ∧
    (∀ q ≤ e.n * e.nSub, μ (e.CO + q) = e.co q) ∧
    (∀ p < e.ncj, μ (e.CJ + p) = e.cj p)

/-- The addresses of the arrays other than `JINV`. -/
def Sr2h2qcfw2Env.Arr {lim : Limits} (e : Sr2h2qcfw2Env lim) (x : ℕ) : Prop :=
  (e.RD ≤ x ∧ x < e.RD + 6 * e.nRD) ∨ (e.PCL ≤ x ∧ x < e.PCL + e.n * e.nSub) ∨
  (e.PH ≤ x ∧ x < e.PH + e.nCls) ∨ (e.ORIG ≤ x ∧ x < e.ORIG + e.nSub) ∨
  (e.CO ≤ x ∧ x < e.CO + e.n * e.nSub + 1) ∨ (e.CJ ≤ x ∧ x < e.CJ + e.ncj)

theorem Sr2h2qcfw2Env.MemB.transfer {lim : Limits} {e : Sr2h2qcfw2Env lim} {μ μ' : ℕ → ℤ}
    (hm : e.MemB μ) (hag : ∀ x, e.Arr x → μ' x = μ x) : e.MemB μ' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  refine ⟨fun i hi f hf => ?_, fun w hw => ?_, fun c hc => ?_, fun a ha => ?_, fun q hq => ?_,
    fun p hp => ?_⟩
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m1 i hi f hf
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m2 w hw
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m3 c hc
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m4 a ha
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m5 q hq
  · rw [hag _ (by unfold Sr2h2qcfw2Env.Arr; omega)]; exact m6 p hp

theorem Sr2h2qcfw2Env.mem_iff {lim : Limits} (e : Sr2h2qcfw2Env lim) (μ : ℕ → ℤ) :
    e.Mem μ ↔ e.MemB μ ∧ ∀ j < e.n, μ (e.JINV + j) = e.jinv j := by
  constructor
  · rintro ⟨m1, m2, m3, m4, m5, m6, m7⟩
    exact ⟨⟨m1, m2, m3, m4, m5, m6⟩, m7⟩
  · rintro ⟨⟨m1, m2, m3, m4, m5, m6⟩, m7⟩
    exact ⟨m1, m2, m3, m4, m5, m6, m7⟩

theorem Sr2h2qcfw2Env.arr_tmp {lim : Limits} (e : Sr2h2qcfw2Env lim) {x : ℕ} (hx : e.Arr x) :
    x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x := by
  unfold Sr2h2qcfw2Env.Arr at hx
  rcases hx with h | h | h | h | h | h
  · have := e.dRD; omega
  · have := e.dPCL; omega
  · have := e.dPH; omega
  · have := e.dORIG; omega
  · have := e.dCO; omega
  · have := e.dCJ; omega

/-- The inverse column map of a column list. -/
def sr2h2qcfw2JinvF (cs : List ℕ) (j : ℕ) : ℕ := if j ∈ cs then cs.idxOf j + 1 else 0

theorem sr2h2qcfw2_getD_inj (cs : List ℕ) (hnd : cs.Nodup) :
    ∀ u < cs.length, ∀ u' < cs.length, cs.getD u 0 = cs.getD u' 0 → u = u' := by
  intro u hu u' hu' h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
    List.getElem?_eq_getElem hu'] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 (by simpa using h)

theorem sr2h2qcfw2_getD_mem (cs : List ℕ) {u : ℕ} (hu : u < cs.length) : cs.getD u 0 ∈ cs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  exact List.getElem_mem hu

/-- The memory after the installation. -/
theorem sr2h2qcfw2_jinv_install {lim : Limits} (e : Sr2h2qcfw2Env lim) {μ μ1 : ℕ → ℤ} (cs : List ℕ)
    (hnd : cs.Nodup) (hlt : ∀ j ∈ cs, j < e.n) (hj0 : ∀ j < e.n, μ (e.JINV + j) = 0)
    (h1 : ∀ u < cs.length, μ1 (e.JINV + cs.getD u 0) = ((1 * (u + 1) : ℕ) : ℤ))
    (h2 : ∀ x, (∀ u < cs.length, x ≠ e.JINV + cs.getD u 0) → μ1 x = μ x) :
    ∀ j < e.n, μ1 (e.JINV + j) = (sr2h2qcfw2JinvF cs j : ℕ) := by
  intro j hj
  unfold sr2h2qcfw2JinvF
  by_cases hjc : j ∈ cs
  · rw [if_pos hjc]
    have hl : cs.idxOf j < cs.length := List.idxOf_lt_length_of_mem hjc
    have hg : cs.getD (cs.idxOf j) 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hjc]; rfl
    have := h1 (cs.idxOf j) hl
    rw [hg] at this
    rw [this]; simp
  · rw [if_neg hjc]
    rw [h2 _ (fun u hu hc => hjc (by
      have : cs.getD u 0 = j := by omega
      rw [← this]; exact sr2h2qcfw2_getD_mem cs hu))]
    rw [hj0 j hj]; simp



/-- The time of the incidence pass. -/
def sr2h2qcfw2IncPassT {lim : Limits} (e : Sr2h2qcfw2Env lim) (LS : ℕ → List ℕ) (R J : ℕ) : ℕ :=
  2 * sr2h2qcfw2JSetT J + sr2h2qcfw2RowsT e LS R + 200

/-- The post of the incidence pass. -/
def sr2h2qcfw2IncPost {lim : Limits} (e : Sr2h2qcfw2Env lim) (LS : ℕ → List ℕ) (R : ℕ)
    (μ : ℕ → ℤ) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  r = (((sr2h2qcfw2Fl LS R).flatMap e.recs).length : ℕ) ∧
  (∀ u (hu : u < ((sr2h2qcfw2Fl LS R).flatMap e.recs).length),
    μ' (e.TJ + u) = (((sr2h2qcfw2Fl LS R).flatMap e.recs)[u]).1 ∧
    μ' (e.TJ + e.cap + u) = (((sr2h2qcfw2Fl LS R).flatMap e.recs)[u]).2.1 ∧
    μ' (e.TJ + 2 * e.cap + u) = (((sr2h2qcfw2Fl LS R).flatMap e.recs)[u]).2.2.1 ∧
    μ' (e.TJ + 3 * e.cap + u) = (((sr2h2qcfw2Fl LS R).flatMap e.recs)[u]).2.2.2) ∧
  (∀ i ≤ R, μ' (e.TJ + 4 * e.cap + i) = (sr2h2qcfw2Offs e LS i : ℕ)) ∧
  ∀ x, (x < e.TJ ∨ e.TJ + 5 * e.cap ≤ x) → μ' x = μ x

theorem Sr2h2qcfw2RowsH.transfer {lim : Limits} {e : Sr2h2qcfw2Env lim} {μ0 μ1 : ℕ → ℤ}
    {R PRW0 LAY : ℕ} {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ0 R PRW0 LAY LS lo)
    (hag : ∀ r < R, μ1 (PRW0 + 3 * r + 1) = μ0 (PRW0 + 3 * r + 1) ∧
      μ1 (PRW0 + 3 * r + 2) = μ0 (PRW0 + 3 * r + 2) ∧
      ∀ m < (LS r).length, μ1 (LAY + lo r + m) = μ0 (LAY + lo r + m)) :
    Sr2h2qcfw2RowsH e μ1 R PRW0 LAY LS lo where
  hR := H.hR
  hspP := H.hspP
  hPo := H.hPo
  hlo := fun r hr => by rw [(hag r hr).1]; exact H.hlo r hr
  hcn := fun r hr => by rw [(hag r hr).2.1]; exact H.hcn r hr
  hlay := fun r hr m hm => by
    rw [(hag r hr).2.2 m hm]; exact H.hlay r hr m hm
  hcw := H.hcw
  hlo_le := H.hlo_le

variable {lim : Limits} {P : Program} {d : ℕ}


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
# Part W (binary-search variant): one incidence pass (`ModSr2Hub2PlanQCoreFRamWBsIncPass`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsIncPass pJ pRows` (args as `sr2h2qcfw2IncPass`: `[R, PRW0, LAY, RD, nSub, PCL, PH, ORIG, MW, CO, CJ, JINV, TJ, cap, CSRC, J]`):
reads `jl = CW[CSRC]` and `jh = CW[CSRC + 6 (J-1)]` (the first and last column name; `jl = 1`, `jh = 0` if `J = 0`), then as before: install the inverse
column map, run the rows (`sr2h2qcfwbsRows`, with `jl`, `jh`), clear the map. Needs the columns sorted and the cell runs sorted.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- First column name (`1` if there is none). -/
def sr2h2qcfwbsJl (cs : List ℕ) : ℕ := if cs.length = 0 then 1 else cs.getD 0 0

/-- Last column name (`0` if there is none). -/
def sr2h2qcfwbsJh (cs : List ℕ) : ℕ := cs.getD (cs.length - 1) 0

/-- Locals `16` count, `17` scratch, `18` jl, `19` jh. -/
def sr2h2qcfwbsIncRest (pJ pRows : ℕ) : Stmt :=
  .call pJ [v 15, v 14, k 6, v 11, k 1] 17 ;;
  .call pRows [k 0, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, k 0,
    k 0, k 0, k 0, k 0, v 18, v 19] 16 ;;
  .call pJ [v 15, v 14, k 6, v 11, k 0] 17 ;;
  .set 0 (v 16)

def sr2h2qcfwbsIncPass (pJ pRows : ℕ) : Stmt :=
  .ite (k 0 <' v 15)
    (.set 18 (M (v 14)) ;; .set 19 (M (v 14 +' k 6 *' (v 15 -' k 1))))
    (.set 18 (k 1) ;; .set 19 (k 0)) ;;
  sr2h2qcfwbsIncRest pJ pRows

/-- The time of the part after the head. -/
def sr2h2qcfwbsIncRestT {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (LS : ℕ → List ℕ)
    (R J : ℕ) : ℕ :=
  2 * sr2h2qcfw2JSetT J + sr2h2qcfwbsRowsT e jl jh LS R + 200

/-- The time of the incidence pass. -/
def sr2h2qcfwbsIncPassT {lim : Limits} (e : Sr2h2qcfw2Env lim) (cs : List ℕ) (LS : ℕ → List ℕ)
    (R : ℕ) : ℕ :=
  2 * sr2h2qcfw2JSetT cs.length +
    sr2h2qcfwbsRowsT e (sr2h2qcfwbsJl cs) (sr2h2qcfwbsJh cs) LS R + 400

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsIncRest_ends {pJ pRows pLay pLB : ℕ}
    (hpJ : P[pJ]? = some sr2h2qcfw2JSet)
    (hpR : P[pRows]? = some (sr2h2qcfwbsRows pLay)) (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hd : d + 3 ≤ lim.depth)
    {e : Sr2h2qcfw2Env lim} {μ : ℕ → ℤ} {jl jh : ℕ} (hJ : Sr2h2qcfwbsJ e jl jh)
    (cs : List ℕ) (hnd : cs.Nodup) (hlt : ∀ j ∈ cs, j < e.n)
    (hje : e.jinv = sr2h2qcfw2JinvF cs)
    (hmB : e.MemB μ) (hj0 : ∀ j < e.n, μ (e.JINV + j) = 0)
    (hArrJ : ∀ x, e.Arr x → x < e.JINV ∨ e.JINV + e.n ≤ x)
    {CSRC : ℕ} (hcs : ∀ u < cs.length, μ (CSRC + 6 * u) = (cs.getD u 0 : ℕ))
    (hCSd : ∀ u < cs.length, (CSRC + 6 * u < e.JINV ∨ e.JINV + e.n ≤ CSRC + 6 * u) ∧
      (CSRC + 6 * u < e.TJ ∨ e.TJ + 5 * e.cap ≤ CSRC + 6 * u) ∧ CSRC + 6 * u < lim.space)
    {R PRW0 LAY : ℕ} {LS : ℕ → List ℕ} {lo : ℕ → ℕ}
    (H : Sr2h2qcfw2RowsH e μ R PRW0 LAY LS lo)
    (hRJ : ∀ r < R, (PRW0 + 3 * r + 1 < e.JINV ∨ e.JINV + e.n ≤ PRW0 + 3 * r + 1) ∧
      (PRW0 + 3 * r + 2 < e.JINV ∨ e.JINV + e.n ≤ PRW0 + 3 * r + 2) ∧
      ∀ m < (LS r).length, (LAY + lo r + m < e.JINV ∨ e.JINV + e.n ≤ LAY + lo r + m))
    (hcapP : ∀ r < R, ∀ m < (LS r).length,
      ((sr2h2qcfw2Fl LS r ++ (LS r).take m).flatMap e.recs).length +
        (e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0))) ≤ e.cap)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap) :
    Ends lim P d (sr2h2qcfwbsIncRest pJ pRows)
      ⟨frame [(R : ℤ), PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ, e.JINV,
        e.TJ, e.cap, CSRC, (cs.length : ℕ), 0, 0, jl, jh], μ⟩ (sr2h2qcfwbsIncRestT e jl jh LS R cs.length)
      fun σ => sr2h2qcfw2IncPost e LS R μ (σ.loc 0) σ.mem := by
  unfold sr2h2qcfwbsIncRest
  have hsw := e.hsw
  have hspJ := e.spJ
  have hw := e.hword
  have hwnn : (0 : ℤ) ≤ ((e).n : ℤ) * (e).nSub := by positivity
  have hsub : cs ⊆ List.range e.n := fun j hj => List.mem_range.2 (hlt j hj)
  have hlen : cs.length ≤ e.n := by simpa using (hnd.subperm hsub).length_le
  have hinj := sr2h2qcfw2_getD_inj cs hnd
  have hcsn : ∀ u < cs.length, cs.getD u 0 < e.n := fun u hu => hlt _ (sr2h2qcfw2_getD_mem cs hu)
  have hJw : (cs.length : ℤ) + 1 ≤ lim.word := by omega
  have hdis : ∀ u < cs.length, ∀ u' < cs.length, CSRC + 6 * u' ≠ e.JINV + cs.getD u 0 := by
    intro u hu u' hu'
    have := (hCSd u' hu').1; have := hcsn u hu; omega
  have hsp : ∀ u < cs.length, CSRC + 6 * u < lim.space ∧ e.JINV + cs.getD u 0 < lim.space := by
    intro u hu
    have := (hCSd u hu).2.2; have := hcsn u hu; omega
  light_call (sr2h2qcfw2JSet_meets (d := d + 1) (col := fun u => cs.getD u 0) (cnt := cs.length)
    (SRC := CSRC) (st := 6) (JINV := e.JINV) (fl := 1) hpJ hcs hinj hdis hsp hsw le_rfl hJw)
    using sr2h2qcfwbsIncRestT with r1 μ1 ⟨hr1, hμ1a, hμ1b⟩
  have hnJ : ∀ x, (∀ u < cs.length, x ≠ e.JINV + cs.getD u 0) → μ1 x = μ x := hμ1b
  have hμ1μ : ∀ x, (x < e.JINV ∨ e.JINV + e.n ≤ x) → μ1 x = μ x := fun x hx =>
    hnJ x (fun u hu hc => by have := hcsn u hu; omega)
  have hmB1 : e.MemB μ1 := hmB.transfer (fun x hx => hμ1μ x (hArrJ x hx))
  have hinst := sr2h2qcfw2_jinv_install e cs hnd hlt hj0 hμ1a hnJ
  have he1 : e.Mem μ1 := (e.mem_iff μ1).2 ⟨hmB1, fun j hj => by rw [hje]; exact hinst j hj⟩
  have H1 : Sr2h2qcfw2RowsH e μ1 R PRW0 LAY LS lo := H.transfer fun r hr =>
    ⟨hμ1μ _ (hRJ r hr).1, hμ1μ _ (hRJ r hr).2.1, fun m hm => hμ1μ _ ((hRJ r hr).2.2 m hm)⟩
  light_call (sr2h2qcfwbsRows_meets (d := d + 1) hpR hL hPB (by omega) hJ he1 H1 hcapP hAcap)
    using sr2h2qcfwbsIncRestT with r2 μ2 ⟨hr2, hst⟩
  obtain ⟨hmem2, hrec2, hoff2, hfr2⟩ := hst
  have hcs2 : ∀ u < cs.length, μ2 (CSRC + 6 * u) = (cs.getD u 0 : ℕ) := by
    intro u hu
    rw [hfr2 _ (hCSd u hu).2.1, hμ1μ _ (hCSd u hu).1]; exact hcs u hu
  light_call (sr2h2qcfw2JSet_meets (d := d + 1) (col := fun u => cs.getD u 0) (cnt := cs.length)
    (SRC := CSRC) (st := 6) (JINV := e.JINV) (fl := 0) hpJ hcs2 hinj hdis hsp hsw (by omega) hJw)
    using sr2h2qcfwbsIncRestT with r3 μ3 ⟨hr3, hμ3a, hμ3b⟩
  light_set (r2) using sr2h2qcfwbsIncRestT
  have hdJ := e.dJ
  have hT3 : ∀ x, (e.TJ ≤ x ∧ x < e.TJ + 5 * e.cap) → μ3 x = μ2 x := fun x hx =>
    hμ3b x (fun u hu hc => by have := hcsn u hu; omega)
  have hRc := H.hR
  refine ⟨hr2, fun u hu => ?_, fun i hi => ?_, fun x hx => ?_⟩
  · have hAc := hAcap R le_rfl
    obtain ⟨a1, a2, a3, a4⟩ := hrec2 u hu
    dsimp only
    rw [hT3 _ (by omega), hT3 _ (by omega), hT3 _ (by omega), hT3 _ (by omega)]
    exact ⟨a1, a2, a3, a4⟩
  · have hAc := hAcap R le_rfl
    dsimp only
    rw [hT3 _ (by omega)]; exact hoff2 i (by omega)
  · dsimp only
    by_cases hxc : ∃ u < cs.length, x = e.JINV + cs.getD u 0
    · obtain ⟨u, hu, rfl⟩ := hxc
      rw [hμ3a u hu, hj0 _ (hcsn u hu)]; simp
    · push_neg at hxc
      rw [hμ3b x hxc, hfr2 x hx]; exact hnJ x hxc


theorem sr2h2qcfwbs_cs_bounds {cs : List ℕ} (hS : cs.Pairwise (· < ·)) {j : ℕ} (hj : j ∈ cs) :
    cs.getD 0 0 ≤ j ∧ j ≤ cs.getD (cs.length - 1) 0 := by
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hj
  have hpos : 0 < cs.length := by omega
  have g0 : cs.getD 0 0 = cs[0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; rfl
  have g1 : cs.getD (cs.length - 1) 0 = cs[cs.length - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [g0, g1]
  have hp := List.pairwise_iff_getElem.1 hS
  constructor
  · by_cases h : u = 0
    · subst h; exact le_rfl
    · exact (hp 0 u hpos hu (by omega)).le
  · by_cases h : u = cs.length - 1
    · subst h; exact le_rfl
    · exact (hp u (cs.length - 1) hu (by omega) (by omega)).le

theorem sr2h2qcfwbsJ_of_cs {lim : Limits} (e : Sr2h2qcfw2Env lim) {cs : List ℕ}
    (hS : cs.Pairwise (· < ·)) (hlt : ∀ j ∈ cs, j < e.n) (hje : e.jinv = sr2h2qcfw2JinvF cs)
    (hrunS : ∀ idx < e.nRD, (e.run idx).Pairwise (· ≤ ·)) :
    Sr2h2qcfwbsJ e (sr2h2qcfwbsJl cs) (sr2h2qcfwbsJh cs) := by
  have hspJ := e.spJ
  have hspCO := e.spCO
  have hnsub : 0 ≤ e.n * e.nSub := Nat.zero_le _
  refine ⟨hrunS, ?_, ?_, ?_, ?_⟩
  · intro idx _ j _ hnot
    rw [hje]
    unfold sr2h2qcfw2JinvF
    split_ifs with hj
    · exfalso
      apply hnot
      have hne : cs.length ≠ 0 := by
        intro h0; rw [List.length_eq_zero_iff] at h0; subst h0; simp at hj
      unfold sr2h2qcfwbsJl sr2h2qcfwbsJh
      rw [if_neg hne]
      exact sr2h2qcfwbs_cs_bounds hS hj
    · rfl
  · unfold sr2h2qcfwbsJl sr2h2qcfwbsJh
    split_ifs with h0
    · omega
    · have hpos : 0 < cs.length := by omega
      have hm : cs.getD 0 0 ∈ cs := sr2h2qcfw2_getD_mem cs hpos
      have := sr2h2qcfwbs_cs_bounds hS hm
      omega
  · unfold sr2h2qcfwbsJl
    split_ifs with h0
    · omega
    · have hpos : 0 < cs.length := by omega
      have := hlt _ (sr2h2qcfw2_getD_mem cs hpos)
      omega
  · unfold sr2h2qcfwbsJh
    by_cases h0 : cs.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simp
    · have hpos : cs.length - 1 < cs.length := by omega
      have := hlt _ (sr2h2qcfw2_getD_mem cs hpos)
      omega


set_option maxHeartbeats 16000000 in
theorem sr2h2qcfwbsIncPass_meets {p pJ pRows pLay pLB : ℕ}
    (hp : P[p]? = some (sr2h2qcfwbsIncPass pJ pRows)) (hpJ : P[pJ]? = some sr2h2qcfw2JSet)
    (hpR : P[pRows]? = some (sr2h2qcfwbsRows pLay)) (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hd : d + 3 ≤ lim.depth)
    {e : Sr2h2qcfw2Env lim} {μ : ℕ → ℤ} (cs : List ℕ) (hnd : cs.Nodup) (hlt : ∀ j ∈ cs, j < e.n)
    (hS : cs.Pairwise (· < ·)) (hrunS : ∀ idx < e.nRD, (e.run idx).Pairwise (· ≤ ·))
    (hje : e.jinv = sr2h2qcfw2JinvF cs)
    (hmB : e.MemB μ) (hj0 : ∀ j < e.n, μ (e.JINV + j) = 0)
    (hArrJ : ∀ x, e.Arr x → x < e.JINV ∨ e.JINV + e.n ≤ x)
    {CSRC : ℕ} (hcs : ∀ u < cs.length, μ (CSRC + 6 * u) = (cs.getD u 0 : ℕ))
    (hCSd : ∀ u < cs.length, (CSRC + 6 * u < e.JINV ∨ e.JINV + e.n ≤ CSRC + 6 * u) ∧
      (CSRC + 6 * u < e.TJ ∨ e.TJ + 5 * e.cap ≤ CSRC + 6 * u) ∧ CSRC + 6 * u < lim.space)
    {R PRW0 LAY : ℕ} {LS : ℕ → List ℕ} {lo : ℕ → ℕ}
    (H : Sr2h2qcfw2RowsH e μ R PRW0 LAY LS lo)
    (hRJ : ∀ r < R, (PRW0 + 3 * r + 1 < e.JINV ∨ e.JINV + e.n ≤ PRW0 + 3 * r + 1) ∧
      (PRW0 + 3 * r + 2 < e.JINV ∨ e.JINV + e.n ≤ PRW0 + 3 * r + 2) ∧
      ∀ m < (LS r).length, (LAY + lo r + m < e.JINV ∨ e.JINV + e.n ≤ LAY + lo r + m))
    (hcapP : ∀ r < R, ∀ m < (LS r).length,
      ((sr2h2qcfw2Fl LS r ++ (LS r).take m).flatMap e.recs).length +
        (e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0))) ≤ e.cap)
    (hAcap : ∀ r ≤ R, ((sr2h2qcfw2Fl LS r).flatMap e.recs).length ≤ e.cap) :
    Meets lim P p d [(R : ℤ), PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ, e.JINV,
      e.TJ, e.cap, CSRC, (cs.length : ℕ)] μ (sr2h2qcfwbsIncPassT e cs LS R)
      (sr2h2qcfw2IncPost e LS R μ) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfwbsIncPass sr2h2qcfwbsIncPassT
  have hJ := sr2h2qcfwbsJ_of_cs e hS hlt hje hrunS
  have hrest := sr2h2qcfwbsIncRest_ends (P := P) (d := d) hpJ hpR hL hPB hd hJ cs hnd hlt hje hmB hj0
    hArrJ hcs hCSd H hRJ hcapP hAcap
  have hsw := e.hsw
  have hw := e.hword
  have hwnn : (0 : ℤ) ≤ ((e).n : ℤ) * (e).nSub := by positivity
  rw [show frame [(R : ℤ), PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH, e.ORIG, e.MW, e.CO, e.CJ, e.JINV,
      e.TJ, e.cap, CSRC, (cs.length : ℕ)] = frame [(R : ℤ), PRW0, LAY, e.RD, e.nSub, e.PCL, e.PH,
      e.ORIG, e.MW, e.CO, e.CJ, e.JINV, e.TJ, e.cap, CSRC, (cs.length : ℕ), 0, 0, 0, 0] from
    (frame_append_zeros _ 4).symm]
  by_cases h0 : cs.length = 0
  · obtain rfl := List.length_eq_zero_iff.1 h0
    have e1 : sr2h2qcfwbsJl ([] : List ℕ) = 1 := by simp [sr2h2qcfwbsJl]
    have e2 : sr2h2qcfwbsJh ([] : List ℕ) = 0 := by simp [sr2h2qcfwbsJh]
    rw [e1, e2] at hrest
    rw [e1, e2]
    light_if hlt0 hge0 : (0 : ℤ) < ((([] : List ℕ).length : ℕ) : ℤ)
    · simp at hlt0
    · light_set (1 : ℤ)
      light_set (0 : ℤ)
      refine (hrest.mono ?_ fun σ h => h)
      unfold sr2h2qcfwbsIncRestT
      simp [Expr.cost]
  · have hpos : 0 < cs.length := by omega
    have e1 : sr2h2qcfwbsJl cs = cs.getD 0 0 := by simp [sr2h2qcfwbsJl, h0]
    have e2 : sr2h2qcfwbsJh cs = cs.getD (cs.length - 1) 0 := rfl
    rw [e1, e2] at hrest
    rw [e1, e2]
    have hl0 : μ ((CSRC : ℤ).toNat) = cs.getD 0 0 := by
      have := hcs 0 hpos; simpa using this
    have hl1 : μ (((CSRC : ℤ) + 6 * ((cs.length : ℤ) - 1)).toNat) = cs.getD (cs.length - 1) 0 := by
      have := hcs (cs.length - 1) (by omega)
      have e : ((CSRC : ℤ) + 6 * ((cs.length : ℤ) - 1)).toNat = CSRC + 6 * (cs.length - 1) := by omega
      rw [e]; exact this
    have hl1' : μ ((CSRC : ℤ) + 6 * ((cs.length : ℤ) - 1)).toNat = cs.getD (cs.length - 1) 0 := hl1
    have hb0 := hlt _ (sr2h2qcfw2_getD_mem cs hpos)
    have hb1 := hlt _ (sr2h2qcfw2_getD_mem cs (by omega : cs.length - 1 < cs.length))
    have hsp0 := (hCSd 0 hpos).2.2
    have hsp1 := (hCSd (cs.length - 1) (by omega)).2.2
    have hspJ := e.spJ
    have hsp0' : CSRC < lim.space := by simpa using hsp0
    have hl0' : μ CSRC = cs.getD 0 0 := by simpa using hcs 0 hpos
    have hw := e.hword
    have hwnn : (0 : ℤ) ≤ ((e).n : ℤ) * (e).nSub := by positivity
    have hwb0 : ((cs.getD 0 0 : ℕ) : ℤ) ≤ lim.word := by omega
    have hwb1 : ((cs.getD (cs.length - 1) 0 : ℕ) : ℤ) ≤ lim.word := by omega
    have hwn0 : (0 : ℤ) ≤ ((cs.getD 0 0 : ℕ) : ℤ) := by positivity
    have hwn1 : (0 : ℤ) ≤ ((cs.getD (cs.length - 1) 0 : ℕ) : ℤ) := by positivity
    light_if hlt0 hge0 : (0 : ℤ) < ((cs.length : ℕ) : ℤ)
    · light_set ((cs.getD 0 0 : ℕ) : ℤ) using hl0, hl0'
      light_set ((cs.getD (cs.length - 1) 0 : ℕ) : ℤ) using hl1, hl1'
      refine (hrest.mono ?_ fun σ h => h)
      unfold sr2h2qcfwbsIncRestT
      simp [Expr.cost]
    · exfalso; apply hge0; exact_mod_cast hpos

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
# Hub planner core, stage F RAM, part W: the header (`ModSr2Hub2PlanQCoreFRamWHdr`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Hdr` (args `[F, a0, ..., a16]`): `mem[F + k] := a_k` for `k < 17`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfw2Hdr : Stmt :=
  .store (v 0 +' k 0) (v 1) ;;
  .store (v 0 +' k 1) (v 2) ;;
  .store (v 0 +' k 2) (v 3) ;;
  .store (v 0 +' k 3) (v 4) ;;
  .store (v 0 +' k 4) (v 5) ;;
  .store (v 0 +' k 5) (v 6) ;;
  .store (v 0 +' k 6) (v 7) ;;
  .store (v 0 +' k 7) (v 8) ;;
  .store (v 0 +' k 8) (v 9) ;;
  .store (v 0 +' k 9) (v 10) ;;
  .store (v 0 +' k 10) (v 11) ;;
  .store (v 0 +' k 11) (v 12) ;;
  .store (v 0 +' k 12) (v 13) ;;
  .store (v 0 +' k 13) (v 14) ;;
  .store (v 0 +' k 14) (v 15) ;;
  .store (v 0 +' k 15) (v 16) ;;
  .store (v 0 +' k 16) (v 17) ;;
  .set 0 (k 0)

/-- Time of `sr2h2qcfw2Hdr`. -/
def sr2h2qcfw2HdrT : ℕ := 1000

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfw2Hdr_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2Hdr) {μ : ℕ → ℤ} {F : ℕ}
    (a : ℕ → ℤ) (hF : F + 17 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (ha : ∀ k < 17, |a k| ≤ lim.word) (h20 : (20 : ℤ) ≤ lim.word) :
    Meets lim P p d [(F : ℤ), a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12,
      a 13, a 14, a 15, a 16] μ sr2h2qcfw2HdrT
      fun r μ' => r = 0 ∧ (∀ k < 17, μ' (F + k) = a k) ∧ ∀ x, (x < F ∨ F + 17 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Hdr sr2h2qcfw2HdrT
  have h0 := ha 0 (by norm_num); have h1 := ha 1 (by norm_num); have h2 := ha 2 (by norm_num)
  have h3 := ha 3 (by norm_num); have h4 := ha 4 (by norm_num); have h5 := ha 5 (by norm_num)
  have h6 := ha 6 (by norm_num); have h7 := ha 7 (by norm_num); have h8 := ha 8 (by norm_num)
  have h9 := ha 9 (by norm_num); have h10 := ha 10 (by norm_num); have h11 := ha 11 (by norm_num)
  have h12 := ha 12 (by norm_num); have h13 := ha 13 (by norm_num); have h14 := ha 14 (by norm_num)
  have h15 := ha 15 (by norm_num); have h16 := ha 16 (by norm_num)
  light_store (F + 0) (a 0)
  light_store (F + 1) (a 1)
  light_store (F + 2) (a 2)
  light_store (F + 3) (a 3)
  light_store (F + 4) (a 4)
  light_store (F + 5) (a 5)
  light_store (F + 6) (a 6)
  light_store (F + 7) (a 7)
  light_store (F + 8) (a 8)
  light_store (F + 9) (a 9)
  light_store (F + 10) (a 10)
  light_store (F + 11) (a 11)
  light_store (F + 12) (a 12)
  light_store (F + 13) (a 13)
  light_store (F + 14) (a 14)
  light_store (F + 15) (a 15)
  light_store (F + 16) (a 16)
  light_set (0 : ℤ)
  refine ⟨by simp [setLocal], fun k hk => ?_, fun x hx => ?_⟩
  · interval_cases k <;> simp [Function.update_apply]
  · simp [Function.update_apply]
    omega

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
# Hub planner core, stage F RAM, part W: strided copy (`ModSr2Hub2PlanQCoreFRamWCopy`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Copy` (args `[cnt, SRC, st, DST]`): `DST[i] := SRC[st * i]` for `i < cnt`.
Used for `ROWV` (stride 3 from `PRW`), `COLS` (stride 6 from `CW`), and the slab (via a filtered variant).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `4` counter. -/
def sr2h2qcfw2Copy : Stmt :=
  Stmt.for 4 (v 0) (.store (v 3 +' v 4) (M (v 1 +' v 2 *' v 4))) ;; .set 0 (k 0)

def sr2h2qcfw2CopyInv (μ : ℕ → ℤ) (cnt SRC st DST : ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (t : ℤ), σ = ⟨frame [(cnt : ℤ), SRC, st, DST, j, t], μc⟩ ∧
    (∀ i < j, μc (DST + i) = μ (SRC + st * i)) ∧ ∀ x, (x < DST ∨ DST + j ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfw2Copy_round {μ : ℕ → ℤ} {cnt SRC st DST j : ℕ} {σ : State} (hj : j < cnt)
    (hdis : ∀ i < cnt, ∀ i' < cnt, SRC + st * i ≠ DST + i')
    (hsp : DST + cnt ≤ lim.space) (hsp2 : ∀ i < cnt, SRC + st * i < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (h : sr2h2qcfw2CopyInv μ cnt SRC st DST j σ) :
    Ends lim P d (.store (v 3 +' v 4) (M (v 1 +' v 2 *' v 4))) σ 200 fun σ' =>
      σ'.loc 4 = ↑j ∧ sr2h2qcfw2CopyInv μ cnt SRC st DST (j + 1)
        { loc := Function.update σ'.loc 4 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, t, rfl, h1, h2⟩ := h
  have hr : μc (SRC + st * j) = μ (SRC + st * j) := h2 _ (by
    have h3 : ∀ i' < cnt, SRC + st * j ≠ DST + i' := fun i' hi => hdis j hj i' hi
    by_contra hc
    simp only [not_or, not_lt, not_le] at hc
    exact h3 (SRC + st * j - DST) (by omega) (by omega))
  have hq := hsp2 j hj
  have hq2 : ((st * j : ℕ) : ℤ) = (st : ℤ) * j := by push_cast; ring
  have hr' : μc (((SRC : ℤ) + st * j).toNat) = μ (SRC + st * j) := by
    have : ((SRC : ℤ) + st * j).toNat = SRC + st * j := by omega
    rw [this]; exact hr
  light_store (DST + j) (μ (SRC + st * j)) using hr'
  refine ⟨by simp, Function.update μc (DST + j) (μ (SRC + st * j)), t, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro i hi
    by_cases e : i = j
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; exact h1 i (by omega)
  · intro x hx
    rw [Function.update_of_ne (by omega)]; exact h2 x (by omega)

/-- Time of `sr2h2qcfw2Copy`. -/
def sr2h2qcfw2CopyT (cnt : ℕ) : ℕ := cnt * 212 + 100

set_option maxHeartbeats 8000000 in
/-- **The strided copy.** -/
theorem sr2h2qcfw2Copy_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2Copy)
    {μ : ℕ → ℤ} {cnt SRC st DST : ℕ}
    (hdis : ∀ i < cnt, ∀ i' < cnt, SRC + st * i ≠ DST + i')
    (hsp : DST + cnt ≤ lim.space) (hsp2 : ∀ i < cnt, SRC + st * i < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(cnt : ℤ), SRC, st, DST] μ (sr2h2qcfw2CopyT cnt)
      fun r μ' => r = 0 ∧ (∀ i < cnt, μ' (DST + i) = μ (SRC + st * i)) ∧
        ∀ x, (x < DST ∨ DST + cnt ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Copy sr2h2qcfw2CopyT
  rw [show frame [(cnt : ℤ), SRC, st, DST] = frame [(cnt : ℤ), SRC, st, DST, 0, 0]
    from (frame_append_zeros _ 2).symm]
  have hm : (cnt : ℤ) ≤ lim.word := by
    have : (cnt : ℤ) ≤ lim.space := by exact_mod_cast (by omega : cnt ≤ lim.space)
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
    (T := cnt * 212 + 10)
    (Q := fun σ => sr2h2qcfw2CopyInv μ cnt SRC st DST cnt σ)
    (sr2h2qcfw2CopyInv μ cnt SRC st DST) cnt (fun _ => 200) ?s1 ?r1 ?d1 ?b1
    hm ?t1) ?_ ?_
  case s1 =>
    refine ⟨μ, 0, ?_, fun i hi => absurd hi (by omega), fun x _ => rfl⟩
    simp [setLocal]
  case r1 =>
    intro j σ hj hl hI
    exact sr2h2qcfw2Copy_round hj hdis hsp hsp2 hsw hI
  case d1 =>
    intro σ hσ hI
    exact hI
  case b1 =>
    rintro j σ hj hl ⟨μc, t, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t1 =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ3 ⟨μc3, t3, rfl, hl3, hfr3⟩
    light_set (0 : ℤ)
    exact ⟨by simp [setLocal], hl3, fun x hx => hfr3 x hx⟩
  · omega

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
# Hub planner core, stage F RAM, part W: the slab half (`ModSr2Hub2PlanQCoreFRamWSlab`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2SlabF` (args `[cnt, SRC, PRT, h, DST]`): the values `x_u = SRC[6 u]` (`u < cnt`) whose parity
`PRT[x_u]` equals `h` are copied, in order, to `DST`; returns their number. (`PRT[i] = i % 2` is a parity table.)
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `5` counter, `6` value, `7` output count. -/
def sr2h2qcfw2SlabF : Stmt :=
  .set 7 (k 0) ;;
  Stmt.for 5 (v 0) (.set 6 (M (v 1 +' k 6 *' v 5)) ;;
    .ite (M (v 2 +' v 6) =' v 3) (.store (v 4 +' v 7) (v 6) ;; .set 7 (v 7 +' k 1)) .skip) ;;
  .set 0 (v 7)

/-- The first `j` values filtered by parity. -/
def sr2h2qcfw2Filt (xs prt : ℕ → ℕ) (h j : ℕ) : List ℕ :=
  ((List.range j).map xs).filter fun x => prt x == h

theorem sr2h2qcfw2Filt_succ (xs prt : ℕ → ℕ) (h j : ℕ) :
    sr2h2qcfw2Filt xs prt h (j + 1) =
      sr2h2qcfw2Filt xs prt h j ++ (if prt (xs j) = h then [xs j] else []) := by
  unfold sr2h2qcfw2Filt
  rw [List.range_succ, List.map_append, List.filter_append]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, beq_iff_eq]

theorem sr2h2qcfw2Filt_length_le (xs prt : ℕ → ℕ) (h j : ℕ) :
    (sr2h2qcfw2Filt xs prt h j).length ≤ j := by
  unfold sr2h2qcfw2Filt
  exact (List.length_filter_le _ _).trans (by simp)

def sr2h2qcfw2SlabInv (μ : ℕ → ℤ) (xs prt : ℕ → ℕ) (cnt SRC PRT h DST : ℕ) (j : ℕ)
    (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (a : ℤ),
    σ = ⟨frame [(cnt : ℤ), SRC, PRT, h, DST, j, a, ((sr2h2qcfw2Filt xs prt h j).length : ℕ)], μc⟩ ∧
    (∀ i (hi : i < (sr2h2qcfw2Filt xs prt h j).length),
      μc (DST + i) = (sr2h2qcfw2Filt xs prt h j)[i]) ∧
    ∀ x, (x < DST ∨ DST + (sr2h2qcfw2Filt xs prt h j).length ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfw2SlabF_round {μ : ℕ → ℤ} {xs prt : ℕ → ℕ} {cnt SRC PRT h DST j : ℕ} {σ : State}
    (hj : j < cnt) (hx : ∀ u < cnt, μ (SRC + 6 * u) = xs u)
    (hp : ∀ u < cnt, μ (PRT + xs u) = prt (xs u))
    (hdis : ∀ u < cnt, (SRC + 6 * u < DST ∨ DST + cnt ≤ SRC + 6 * u) ∧
      (PRT + xs u < DST ∨ DST + cnt ≤ PRT + xs u))
    (hsp : ∀ u < cnt, SRC + 6 * u < lim.space ∧ PRT + xs u < lim.space)
    (hD : DST + cnt ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hxw : ∀ u < cnt, xs u ≤ lim.word) (hcw : cnt + 1 ≤ lim.word)
    (h6 : (6 : ℤ) ≤ lim.word)
    (hI : sr2h2qcfw2SlabInv μ xs prt cnt SRC PRT h DST j σ) :
    Ends lim P d (.set 6 (M (v 1 +' k 6 *' v 5)) ;;
    .ite (M (v 2 +' v 6) =' v 3) (.store (v 4 +' v 7) (v 6) ;; .set 7 (v 7 +' k 1)) .skip) σ 800
      fun σ' => σ'.loc 5 = ↑j ∧ sr2h2qcfw2SlabInv μ xs prt cnt SRC PRT h DST (j + 1)
        { loc := Function.update σ'.loc 5 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, a, rfl, h1, h2⟩ := hI
  set L := (sr2h2qcfw2Filt xs prt h j).length with hL
  have hLj : L ≤ j := sr2h2qcfw2Filt_length_le xs prt h j
  obtain ⟨hd1, hd2⟩ := hdis j hj
  obtain ⟨hs1, hs2⟩ := hsp j hj
  have eX : μc (((SRC : ℤ) + 6 * j).toNat) = xs j := by
    have : ((SRC : ℤ) + 6 * j).toNat = SRC + 6 * j := by omega
    rw [this, h2 _ (by omega)]; exact hx j hj
  have eP : μc (((PRT : ℤ) + xs j).toNat) = prt (xs j) := by
    have : ((PRT : ℤ) + xs j).toNat = PRT + xs j := by omega
    rw [this, h2 _ (by omega)]; exact hp j hj
  have eX' : μc (SRC + 6 * j) = xs j := by rw [h2 _ (by omega)]; exact hx j hj
  have eP' : μc (PRT + xs j) = prt (xs j) := by rw [h2 _ (by omega)]; exact hp j hj
  have hxj := hxw j hj
  light_set (xs j : ℤ) using eX, eX'
  light_if hq hn : ((prt (xs j) : ℕ) : ℤ) = (h : ℤ) using eP, eP'
  · have hqe : prt (xs j) = h := by exact_mod_cast hq
    have hLc : L + 1 ≤ cnt := by omega
    light_store (DST + L) (xs j : ℤ)
    light_set ((L + 1 : ℕ) : ℤ)
    have hF : sr2h2qcfw2Filt xs prt h (j + 1) = sr2h2qcfw2Filt xs prt h j ++ [xs j] := by
      rw [sr2h2qcfw2Filt_succ, if_pos hqe]
    have hlen : (sr2h2qcfw2Filt xs prt h (j + 1)).length = L + 1 := by rw [hF]; simp [hL]
    refine ⟨by simp [setLocal, frame], Function.update μc (DST + L) (xs j : ℤ), xs j, ?_, ?_, ?_⟩
    · rw [hlen]; simp only []
      rw [update_frame_setLocal]; simp [setLocal]
    · intro i hi
      have hg : (sr2h2qcfw2Filt xs prt h (j + 1))[i] =
          (sr2h2qcfw2Filt xs prt h j ++ [xs j])[i]'(by rw [← hF]; exact hi) :=
        List.getElem_of_eq hF _
      rw [hg]
      by_cases hi' : i < L
      · rw [List.getElem_append_left (by omega), Function.update_of_ne (by omega)]
        exact h1 i hi'
      · have : i = L := by omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp [hL]
    · intro x hx
      rw [hlen] at hx
      rw [Function.update_of_ne (by omega)]
      exact h2 x (by omega)
  · have hqe : ¬ prt (xs j) = h := by intro e; exact hn (by exact_mod_cast e)
    light_skip
    have hF : sr2h2qcfw2Filt xs prt h (j + 1) = sr2h2qcfw2Filt xs prt h j := by
      rw [sr2h2qcfw2Filt_succ, if_neg hqe, List.append_nil]
    refine ⟨by simp [setLocal, frame], μc, xs j, ?_, ?_, ?_⟩
    · rw [hF]; simp only []
      rw [update_frame_setLocal]; simp [setLocal, hL]
    · intro i hi
      simp only [List.getElem_of_eq hF hi]
      exact h1 i (by rw [← hF]; exact hi)
    · intro x hx
      rw [hF] at hx
      exact h2 x hx

/-- Time of `sr2h2qcfw2SlabF`. -/
def sr2h2qcfw2SlabFT (cnt : ℕ) : ℕ := cnt * 810 + 1000

set_option maxHeartbeats 8000000 in
/-- **The slab half.** -/
theorem sr2h2qcfw2SlabF_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2SlabF)
    {μ : ℕ → ℤ} {xs prt : ℕ → ℕ} {cnt SRC PRT h DST : ℕ}
    (hx : ∀ u < cnt, μ (SRC + 6 * u) = xs u)
    (hpr : ∀ u < cnt, μ (PRT + xs u) = prt (xs u))
    (hdis : ∀ u < cnt, (SRC + 6 * u < DST ∨ DST + cnt ≤ SRC + 6 * u) ∧
      (PRT + xs u < DST ∨ DST + cnt ≤ PRT + xs u))
    (hsp : ∀ u < cnt, SRC + 6 * u < lim.space ∧ PRT + xs u < lim.space)
    (hD : DST + cnt ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hxw : ∀ u < cnt, xs u ≤ lim.word) (hcw : cnt + 1 ≤ lim.word) (h6 : (6 : ℤ) ≤ lim.word) :
    Meets lim P p d [(cnt : ℤ), SRC, PRT, h, DST] μ (sr2h2qcfw2SlabFT cnt)
      fun r μ' => r = ((sr2h2qcfw2Filt xs prt h cnt).length : ℕ) ∧
        (∀ i (hi : i < (sr2h2qcfw2Filt xs prt h cnt).length),
          μ' (DST + i) = (sr2h2qcfw2Filt xs prt h cnt)[i]) ∧
        ∀ x, (x < DST ∨ DST + (sr2h2qcfw2Filt xs prt h cnt).length ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2SlabF sr2h2qcfw2SlabFT
  rw [show frame [(cnt : ℤ), SRC, PRT, h, DST] = frame [(cnt : ℤ), SRC, PRT, h, DST, 0, 0, 0]
    from (frame_append_zeros _ 3).symm]
  have hm : (cnt : ℤ) ≤ lim.word := by omega
  light_set (0 : ℤ)
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 5) (hi := v 0)
    (T := cnt * 810 + 10)
    (Q := fun σ => sr2h2qcfw2SlabInv μ xs prt cnt SRC PRT h DST cnt σ)
    (sr2h2qcfw2SlabInv μ xs prt cnt SRC PRT h DST) cnt (fun _ => 800) ?s ?r ?d ?b hm ?t) ?_ ?_
  case s =>
    refine ⟨μ, 0, ?_, fun i hi => absurd hi (by simp [sr2h2qcfw2Filt]), fun x _ => ?_⟩
    · simp [setLocal, sr2h2qcfw2Filt]
    · rfl
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfw2SlabF_round hj hx hpr hdis hsp hD hsw hxw hcw h6 hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, a, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ3 ⟨μc3, a3, rfl, hrec, hfr⟩
    light_set (((sr2h2qcfw2Filt xs prt h cnt).length : ℕ) : ℤ)
    exact ⟨by simp [setLocal, frame], hrec, hfr⟩
  · simp [Expr.cost]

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
# Hub planner core, stage F RAM, part W: the table of a piece (`ModSr2Hub2PlanQCoreFRamWPcB`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2PcB pCopy pSlab pHdr` (args `[F, R, J, nInc, tail, N, f, e, wRed, s, PRW0, CSRC, SSRC, sCnt, par, PRT, TJ, cap]`):
lays out the piece table at `F` (header 17 | ROWV R | INC_OFF R+1 | INC_J, INC_D, INC_SH, INC_POOL (nInc each) | COLS J | SLAB I),
copies `ROWV[i] = PRW0[3 i]`, `INC_OFF` and the four incidence arrays from the temporary region `TJ + a cap`, `COLS[u] = CSRC[6 u]`, the
parity-`par` slab `SSRC[6 u]` (`u < sCnt`), writes the header, and returns the end `F + 17 + 2R + 1 + 4 nInc + J + I`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `18..25` the addresses, `26` slab length `I`, `27` call scratch. -/
def sr2h2qcfw2PcB (pCopy pSlab pHdr : ℕ) : Stmt :=
  .set 18 (v 0 +' k 17) ;;
  .set 19 (v 18 +' v 1) ;;
  .set 20 (v 19 +' v 1 +' k 1) ;;
  .set 21 (v 20 +' v 3) ;;
  .set 22 (v 21 +' v 3) ;;
  .set 23 (v 22 +' v 3) ;;
  .set 24 (v 23 +' v 3) ;;
  .set 25 (v 24 +' v 2) ;;
  .call pCopy [v 1, v 10, k 3, v 18] 27 ;;
  .call pCopy [v 1 +' k 1, v 16 +' v 17 *' k 4, k 1, v 19] 27 ;;
  .call pCopy [v 3, v 16, k 1, v 20] 27 ;;
  .call pCopy [v 3, v 16 +' v 17, k 1, v 21] 27 ;;
  .call pCopy [v 3, v 16 +' v 17 *' k 2, k 1, v 22] 27 ;;
  .call pCopy [v 3, v 16 +' v 17 *' k 3, k 1, v 23] 27 ;;
  .call pCopy [v 2, v 11, k 6, v 24] 27 ;;
  .call pSlab [v 13, v 12, v 15, v 14, v 25] 26 ;;
  .call pHdr [v 0, v 1, v 2, v 26, v 4, v 5, v 6, v 7, v 8, v 9, v 18, v 19, v 20, v 21, v 22, v 23,
    v 24, v 25] 27 ;;
  .set 0 (v 25 +' v 26)

/-- The time of `sr2h2qcfw2PcB`. -/
def sr2h2qcfw2PcBT (R J nInc sCnt : ℕ) : ℕ :=
  sr2h2qcfw2CopyT R + sr2h2qcfw2CopyT (R + 1) + 4 * sr2h2qcfw2CopyT nInc + sr2h2qcfw2CopyT J +
    sr2h2qcfw2SlabFT sCnt + sr2h2qcfw2HdrT + 1000

variable {lim : Limits} {P : Program} {d : ℕ}


set_option maxHeartbeats 32000000 in
theorem sr2h2qcfw2PcB_meets {p pCopy pSlab pHdr : ℕ} (hp : P[p]? = some (sr2h2qcfw2PcB pCopy pSlab pHdr))
    (hpC : P[pCopy]? = some sr2h2qcfw2Copy) (hpS : P[pSlab]? = some sr2h2qcfw2SlabF)
    (hpH : P[pHdr]? = some sr2h2qcfw2Hdr) (hd : d + 1 ≤ lim.depth)
    {μ : ℕ → ℤ} {F R J nInc tail N f e wRed s PRW0 CSRC SSRC sCnt par PRT TJ cap : ℕ}
    {rowv offs : ℕ → ℕ} {A : List (ℕ × ℕ × ℕ × ℕ)} {col xs prt : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h30 : (30 : ℤ) ≤ lim.word)
    (hrowv : ∀ i < R, μ (PRW0 + 3 * i) = rowv i) (hoffs : ∀ i ≤ R, μ (TJ + 4 * cap + i) = offs i)
    (hAl : A.length = nInc)
    (hrec : ∀ u (hu : u < A.length), μ (TJ + u) = (A[u]).1 ∧ μ (TJ + cap + u) = (A[u]).2.1 ∧
      μ (TJ + 2 * cap + u) = (A[u]).2.2.1 ∧ μ (TJ + 3 * cap + u) = (A[u]).2.2.2)
    (hcol : ∀ u < J, μ (CSRC + 6 * u) = col u)
    (hx : ∀ u < sCnt, μ (SSRC + 6 * u) = xs u) (hpr : ∀ u < sCnt, μ (PRT + xs u) = prt (xs u))
    (hZR : ∀ i < R, F + 17 + R + (R + 1) + 4 * nInc + J + sCnt ≤ PRW0 + 3 * i ∧ PRW0 + 3 * i < lim.space)
    (hZT : F + 17 + R + (R + 1) + 4 * nInc + J + sCnt ≤ TJ) (hTs : TJ + 5 * cap ≤ lim.space)
    (hnc : nInc ≤ cap) (hRc : R + 1 ≤ cap)
    (hZC : ∀ u < J, F + 17 + R + (R + 1) + 4 * nInc + J + sCnt ≤ CSRC + 6 * u ∧ CSRC + 6 * u < lim.space)
    (hZS : ∀ u < sCnt, F + 17 + R + (R + 1) + 4 * nInc + J + sCnt ≤ SSRC + 6 * u ∧
      F + 17 + R + (R + 1) + 4 * nInc + J + sCnt ≤ PRT + xs u ∧ SSRC + 6 * u < lim.space ∧
      PRT + xs u < lim.space)
    (hxw : ∀ u < sCnt, xs u ≤ lim.word)
    (hpw : tail ≤ lim.word ∧ N ≤ lim.word ∧ f ≤ lim.word ∧ e ≤ lim.word ∧ wRed ≤ lim.word ∧
      s ≤ lim.word) :
    Meets lim P p d [(F : ℤ), R, J, nInc, tail, N, f, e, wRed, s, PRW0, CSRC, SSRC, sCnt, par, PRT, TJ,
      cap] μ (sr2h2qcfw2PcBT R J nInc sCnt) fun r μ' =>
      r = ((F + 17 + R + (R + 1) + 4 * nInc + J + (sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ) ∧
      (μ' F = R ∧ μ' (F + 1) = J ∧ μ' (F + 2) = ((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) ∧
        μ' (F + 3) = tail ∧ μ' (F + 4) = N ∧ μ' (F + 5) = f ∧ μ' (F + 6) = e ∧ μ' (F + 7) = wRed ∧
        μ' (F + 8) = s ∧ μ' (F + 9) = ((F + 17 : ℕ) : ℤ) ∧ μ' (F + 10) = ((F + 17 + R : ℕ) : ℤ) ∧
        μ' (F + 11) = ((F + 17 + R + (R + 1) : ℕ) : ℤ) ∧
        μ' (F + 12) = ((F + 17 + R + (R + 1) + nInc : ℕ) : ℤ) ∧
        μ' (F + 13) = ((F + 17 + R + (R + 1) + 2 * nInc : ℕ) : ℤ) ∧
        μ' (F + 14) = ((F + 17 + R + (R + 1) + 3 * nInc : ℕ) : ℤ) ∧
        μ' (F + 15) = ((F + 17 + R + (R + 1) + 4 * nInc : ℕ) : ℤ) ∧
        μ' (F + 16) = ((F + 17 + R + (R + 1) + 4 * nInc + J : ℕ) : ℤ)) ∧
      (∀ i < R, μ' (F + 17 + i) = rowv i) ∧
      (∀ i ≤ R, μ' (F + 17 + R + i) = offs i) ∧
      (∀ u (hu : u < A.length),
        μ' (F + 17 + R + (R + 1) + u) = (A[u]).1 ∧
        μ' (F + 17 + R + (R + 1) + nInc + u) = (A[u]).2.1 ∧
        μ' (F + 17 + R + (R + 1) + 2 * nInc + u) = (A[u]).2.2.1 ∧
        μ' (F + 17 + R + (R + 1) + 3 * nInc + u) = (A[u]).2.2.2) ∧
      (∀ u < J, μ' (F + 17 + R + (R + 1) + 4 * nInc + u) = col u) ∧
      (∀ i (hi : i < (sr2h2qcfw2Filt xs prt par sCnt).length),
        μ' (F + 17 + R + (R + 1) + 4 * nInc + J + i) = (sr2h2qcfw2Filt xs prt par sCnt)[i]) ∧
      ∀ x, (x < F ∨ F + 17 + R + (R + 1) + 4 * nInc + J + (sr2h2qcfw2Filt xs prt par sCnt).length ≤ x) →
        μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2PcB sr2h2qcfw2PcBT
  have hIle := sr2h2qcfw2Filt_length_le xs prt par sCnt
  obtain ⟨hpt, hpN, hpf, hpe, hpw', hps⟩ := hpw
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = F + 17 + R + (R + 1) + 4 * nInc + J + sCnt := ⟨_, rfl⟩
  rw [← hZ] at hZR hZT hZC hZS
  have hZs : Z ≤ lim.space := by omega
  have hZc : (Z : ℤ) ≤ lim.space := by exact_mod_cast hZs
  have hZw : (Z : ℤ) ≤ lim.word := by omega
  light_set ((F + 17 : ℕ) : ℤ)
  light_set ((F + 17 + R : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) + nInc : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) + 2 * nInc : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) + 3 * nInc : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) + 4 * nInc : ℕ) : ℤ)
  light_set ((F + 17 + R + (R + 1) + 4 * nInc + J : ℕ) : ℤ)
  -- ROWV
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (cnt := R) (SRC := PRW0) (st := 3) (DST := F + 17) hpC
    (fun i hi i' hi' => by have := hZR i hi; omega) (by omega)
    (fun i hi => (hZR i hi).2) hsw) using sr2h2qcfw2PcBT with r1 μ1 ⟨hr1, hD1, hf1⟩
  have hz1 : ∀ x, Z ≤ x → μ1 x = μ x := fun x hx => hf1 x (by omega)
  -- INC_OFF
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ1) (cnt := R + 1) (SRC := TJ + 4 * cap) (st := 1)
    (DST := F + 17 + R) hpC (fun i hi i' hi' => by omega) (by omega) (fun i hi => by omega) hsw)
    using sr2h2qcfw2PcBT with r2 μ2 ⟨hr2, hD2, hf2⟩
  have hz2 : ∀ x, Z ≤ x → μ2 x = μ x := fun x hx => by rw [hf2 x (by omega)]; exact hz1 x hx
  -- INC_J
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ2) (cnt := nInc) (SRC := TJ) (st := 1)
    (DST := F + 17 + R + (R + 1)) hpC (fun i hi i' hi' => by omega) (by omega) (fun i hi => by omega) hsw)
    using sr2h2qcfw2PcBT with r3 μ3 ⟨hr3, hD3, hf3⟩
  have hz3 : ∀ x, Z ≤ x → μ3 x = μ x := fun x hx => by rw [hf3 x (by omega)]; exact hz2 x hx
  -- INC_D
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ3) (cnt := nInc) (SRC := TJ + cap) (st := 1)
    (DST := F + 17 + R + (R + 1) + nInc) hpC (fun i hi i' hi' => by omega) (by omega)
    (fun i hi => by omega) hsw)
    using sr2h2qcfw2PcBT with r4 μ4 ⟨hr4, hD4, hf4⟩
  have hz4 : ∀ x, Z ≤ x → μ4 x = μ x := fun x hx => by rw [hf4 x (by omega)]; exact hz3 x hx
  -- INC_SH
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ4) (cnt := nInc) (SRC := TJ + 2 * cap) (st := 1)
    (DST := F + 17 + R + (R + 1) + 2 * nInc) hpC (fun i hi i' hi' => by omega) (by omega)
    (fun i hi => by omega) hsw)
    using sr2h2qcfw2PcBT with r5 μ5 ⟨hr5, hD5, hf5⟩
  have hz5 : ∀ x, Z ≤ x → μ5 x = μ x := fun x hx => by rw [hf5 x (by omega)]; exact hz4 x hx
  -- INC_POOL
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ5) (cnt := nInc) (SRC := TJ + 3 * cap) (st := 1)
    (DST := F + 17 + R + (R + 1) + 3 * nInc) hpC (fun i hi i' hi' => by omega) (by omega)
    (fun i hi => by omega) hsw)
    using sr2h2qcfw2PcBT with r6 μ6 ⟨hr6, hD6, hf6⟩
  have hz6 : ∀ x, Z ≤ x → μ6 x = μ x := fun x hx => by rw [hf6 x (by omega)]; exact hz5 x hx
  -- COLS
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (μ := μ6) (cnt := J) (SRC := CSRC) (st := 6)
    (DST := F + 17 + R + (R + 1) + 4 * nInc) hpC
    (fun i hi i' hi' => by have := hZC i hi; omega) (by omega) (fun i hi => (hZC i hi).2) hsw)
    using sr2h2qcfw2PcBT with r7 μ7 ⟨hr7, hD7, hf7⟩
  have hz7 : ∀ x, Z ≤ x → μ7 x = μ x := fun x hx => by rw [hf7 x (by omega)]; exact hz6 x hx
  -- SLAB
  have hx7 : ∀ u < sCnt, μ7 (SSRC + 6 * u) = xs u := fun u hu => by
    rw [hz7 _ (hZS u hu).1]; exact hx u hu
  have hpr7 : ∀ u < sCnt, μ7 (PRT + xs u) = prt (xs u) := fun u hu => by
    rw [hz7 _ (hZS u hu).2.1]; exact hpr u hu
  light_call (sr2h2qcfw2SlabF_meets (d := d + 1) (μ := μ7) (xs := xs) (prt := prt) (cnt := sCnt)
    (SRC := SSRC) (PRT := PRT) (h := par) (DST := F + 17 + R + (R + 1) + 4 * nInc + J) hpS hx7 hpr7
    (fun u hu => by have := hZS u hu; omega) (fun u hu => ⟨(hZS u hu).2.2.1, (hZS u hu).2.2.2⟩)
    (by omega) hsw hxw (by omega) (by omega))
    using sr2h2qcfw2PcBT with r8 μ8 ⟨hr8, hD8, hf8⟩
  subst hr8
  have hz8 : ∀ x, Z ≤ x → μ8 x = μ x := fun x hx => by rw [hf8 x (by omega)]; exact hz7 x hx
  have hIw : (((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ) ≤ lim.word := by
    have : (((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (by omega : (sr2h2qcfw2Filt xs prt par sCnt).length ≤ lim.space)
    omega
  have hha : ∀ k < 17, |(fun k : ℕ => match k with
      | 0 => (R : ℤ) | 1 => (J : ℤ) | 2 => (((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ)
      | 3 => (tail : ℤ) | 4 => (N : ℤ) | 5 => (f : ℤ) | 6 => (e : ℤ) | 7 => (wRed : ℤ)
      | 8 => (s : ℤ) | 9 => ((F + 17 : ℕ) : ℤ) | 10 => ((F + 17 + R : ℕ) : ℤ)
      | 11 => ((F + 17 + R + (R + 1) : ℕ) : ℤ) | 12 => ((F + 17 + R + (R + 1) + nInc : ℕ) : ℤ)
      | 13 => ((F + 17 + R + (R + 1) + 2 * nInc : ℕ) : ℤ)
      | 14 => ((F + 17 + R + (R + 1) + 3 * nInc : ℕ) : ℤ)
      | 15 => ((F + 17 + R + (R + 1) + 4 * nInc : ℕ) : ℤ)
      | 16 => ((F + 17 + R + (R + 1) + 4 * nInc + J : ℕ) : ℤ) | _ => 0) k| ≤ lim.word := by
    intro k hk
    interval_cases k <;> simp only [abs_le] <;> constructor <;> push_cast <;> omega
  light_call (sr2h2qcfw2Hdr_meets (d := d + 1) (μ := μ8) (F := F) (a := fun k : ℕ => match k with
      | 0 => (R : ℤ) | 1 => (J : ℤ) | 2 => (((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ)
      | 3 => (tail : ℤ) | 4 => (N : ℤ) | 5 => (f : ℤ) | 6 => (e : ℤ) | 7 => (wRed : ℤ)
      | 8 => (s : ℤ) | 9 => ((F + 17 : ℕ) : ℤ) | 10 => ((F + 17 + R : ℕ) : ℤ)
      | 11 => ((F + 17 + R + (R + 1) : ℕ) : ℤ) | 12 => ((F + 17 + R + (R + 1) + nInc : ℕ) : ℤ)
      | 13 => ((F + 17 + R + (R + 1) + 2 * nInc : ℕ) : ℤ)
      | 14 => ((F + 17 + R + (R + 1) + 3 * nInc : ℕ) : ℤ)
      | 15 => ((F + 17 + R + (R + 1) + 4 * nInc : ℕ) : ℤ)
      | 16 => ((F + 17 + R + (R + 1) + 4 * nInc + J : ℕ) : ℤ) | _ => 0) hpH (by omega) hsw hha
      (by omega))
    using sr2h2qcfw2PcBT with r9 μ9 ⟨hr9, hD9, hf9⟩
  light_set (((F + 17 + R + (R + 1) + 4 * nInc + J + (sr2h2qcfw2Filt xs prt par sCnt).length : ℕ)) : ℤ)
    using sr2h2qcfw2PcBT
  have hh : ∀ k < 17, μ9 (F + k) = (fun k : ℕ => match k with
      | 0 => (R : ℤ) | 1 => (J : ℤ) | 2 => (((sr2h2qcfw2Filt xs prt par sCnt).length : ℕ) : ℤ)
      | 3 => (tail : ℤ) | 4 => (N : ℤ) | 5 => (f : ℤ) | 6 => (e : ℤ) | 7 => (wRed : ℤ)
      | 8 => (s : ℤ) | 9 => ((F + 17 : ℕ) : ℤ) | 10 => ((F + 17 + R : ℕ) : ℤ)
      | 11 => ((F + 17 + R + (R + 1) : ℕ) : ℤ) | 12 => ((F + 17 + R + (R + 1) + nInc : ℕ) : ℤ)
      | 13 => ((F + 17 + R + (R + 1) + 2 * nInc : ℕ) : ℤ)
      | 14 => ((F + 17 + R + (R + 1) + 3 * nInc : ℕ) : ℤ)
      | 15 => ((F + 17 + R + (R + 1) + 4 * nInc : ℕ) : ℤ)
      | 16 => ((F + 17 + R + (R + 1) + 4 * nInc + J : ℕ) : ℤ) | _ => 0) k := hD9
  refine ⟨by simp [frame, setLocal], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun i hi => ?_, fun i hi => ?_, fun u hu => ?_, fun u hu => ?_, fun i hi => ?_, fun x hx => ?_⟩
  all_goals dsimp only
  · simpa using hh 0 (by norm_num)
  · simpa using hh 1 (by norm_num)
  · simpa using hh 2 (by norm_num)
  · simpa using hh 3 (by norm_num)
  · simpa using hh 4 (by norm_num)
  · simpa using hh 5 (by norm_num)
  · simpa using hh 6 (by norm_num)
  · simpa using hh 7 (by norm_num)
  · simpa using hh 8 (by norm_num)
  · simpa using hh 9 (by norm_num)
  · simpa using hh 10 (by norm_num)
  · simpa using hh 11 (by norm_num)
  · simpa using hh 12 (by norm_num)
  · simpa using hh 13 (by norm_num)
  · simpa using hh 14 (by norm_num)
  · simpa using hh 15 (by norm_num)
  · simpa using hh 16 (by norm_num)
  · rw [hf9 (F + 17 + i) (by omega), hf8 (F + 17 + i) (by omega), hf7 (F + 17 + i) (by omega), hf6 (F + 17 + i) (by omega), hf5 (F + 17 + i) (by omega), hf4 (F + 17 + i) (by omega), hf3 (F + 17 + i) (by omega), hf2 (F + 17 + i) (by omega)]
    rw [hD1 i hi, hrowv i hi]
  · rw [hf9 (F + 17 + R + i) (by omega), hf8 (F + 17 + R + i) (by omega), hf7 (F + 17 + R + i) (by omega), hf6 (F + 17 + R + i) (by omega), hf5 (F + 17 + R + i) (by omega), hf4 (F + 17 + R + i) (by omega), hf3 (F + 17 + R + i) (by omega)]
    have h2 := hD2 i (by omega)
    simp only [one_mul] at h2
    rw [h2, hz1 _ (by omega)]; exact hoffs i hi
  · have hu' : u < nInc := by omega
    obtain ⟨a1, a2, a3, a4⟩ := hrec u hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf9 (F + 17 + R + (R + 1) + u) (by omega), hf8 (F + 17 + R + (R + 1) + u) (by omega), hf7 (F + 17 + R + (R + 1) + u) (by omega), hf6 (F + 17 + R + (R + 1) + u) (by omega), hf5 (F + 17 + R + (R + 1) + u) (by omega), hf4 (F + 17 + R + (R + 1) + u) (by omega)]
      have h2 := hD3 u hu'
      simp only [one_mul] at h2
      rw [h2, hz2 _ (by omega)]; exact a1
    · rw [hf9 (F + 17 + R + (R + 1) + nInc + u) (by omega), hf8 (F + 17 + R + (R + 1) + nInc + u) (by omega), hf7 (F + 17 + R + (R + 1) + nInc + u) (by omega), hf6 (F + 17 + R + (R + 1) + nInc + u) (by omega), hf5 (F + 17 + R + (R + 1) + nInc + u) (by omega)]
      have h2 := hD4 u hu'
      simp only [one_mul] at h2
      rw [h2, hz3 _ (by omega)]; exact a2
    · rw [hf9 (F + 17 + R + (R + 1) + 2 * nInc + u) (by omega), hf8 (F + 17 + R + (R + 1) + 2 * nInc + u) (by omega), hf7 (F + 17 + R + (R + 1) + 2 * nInc + u) (by omega), hf6 (F + 17 + R + (R + 1) + 2 * nInc + u) (by omega)]
      have h2 := hD5 u hu'
      simp only [one_mul] at h2
      rw [h2, hz4 _ (by omega)]; exact a3
    · rw [hf9 (F + 17 + R + (R + 1) + 3 * nInc + u) (by omega), hf8 (F + 17 + R + (R + 1) + 3 * nInc + u) (by omega), hf7 (F + 17 + R + (R + 1) + 3 * nInc + u) (by omega)]
      have h2 := hD6 u hu'
      simp only [one_mul] at h2
      rw [h2, hz5 _ (by omega)]; exact a4
  · rw [hf9 (F + 17 + R + (R + 1) + 4 * nInc + u) (by omega), hf8 (F + 17 + R + (R + 1) + 4 * nInc + u) (by omega)]
    rw [hD7 u hu, hz6 _ (hZC u hu).1]; exact hcol u hu
  · rw [hf9 (F + 17 + R + (R + 1) + 4 * nInc + J + i) (by omega)]
    exact hD8 i hi
  · rw [hf9 x (by omega), hf8 x (by omega), hf7 x (by omega), hf6 x (by omega), hf5 x (by omega), hf4 x (by omega), hf3 x (by omega), hf2 x (by omega), hf1 x (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F RAM, part W: the data of a piece (`ModSr2Hub2PlanQCoreFRamWPcD`)

Prefix `sr2h2qcfw2`. The clean interface of part W: `Sr2h2qcfw2Glob` (addresses and the entry memory `μ0`), `Sr2h2qcfw2PcData` (the pure
description of the piece of a key) and `Sr2h2qcfw2PcFacts` (the memory facts about `μ0` that the piece procedure reads).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The environment of one piece: the inverse column map of its columns `cs`. -/
def Sr2h2qcfw2Env.withJ {lim : Limits} (e : Sr2h2qcfw2Env lim) (cs : List ℕ) : Sr2h2qcfw2Env lim :=
  { e with jinv := fun j => min (sr2h2qcfw2JinvF cs j) e.n
           hjinvB := fun j _ => min_le_right _ _ }

theorem Sr2h2qcfw2Env.withJ_jinv {lim : Limits} (e : Sr2h2qcfw2Env lim) (cs : List ℕ)
    (hnd : cs.Nodup) (hlt : ∀ j ∈ cs, j < e.n) : (e.withJ cs).jinv = sr2h2qcfw2JinvF cs := by
  funext j
  show min (sr2h2qcfw2JinvF cs j) e.n = _
  refine min_eq_left ?_
  unfold sr2h2qcfw2JinvF
  split_ifs with h
  · have : cs.idxOf j < cs.length := List.idxOf_lt_length_of_mem h
    have hsub : cs ⊆ List.range e.n := fun j hj => List.mem_range.2 (hlt j hj)
    have hlen : cs.length ≤ e.n := by simpa using (hnd.subperm hsub).length_le
    omega
  · exact Nat.zero_le _

/-- The global addresses and the entry memory. `LO`: every input and the temporary region lies at or above `LO`; the tables are
written below `LO`. -/
structure Sr2h2qcfw2Glob (lim : Limits) where
  μ0 : ℕ → ℤ
  e : Sr2h2qcfw2Env lim
  RE : ℕ
  KEYS : ℕ
  PRW : ℕ
  LAY : ℕ
  PAR : ℕ
  CW : ℕ
  COFF : ℕ
  SW : ℕ
  SOFF : ℕ
  PRT : ℕ
  LO : ℕ
  nPc : ℕ

/-- The pure data of the piece of one key. -/
structure Sr2h2qcfw2PcData where
  τ : ℕ
  cc : ℕ
  rowLo : ℕ
  R : ℕ
  tail : ℕ
  N : ℕ
  f : ℕ
  ev : ℕ
  wRed : ℕ
  s : ℕ
  bC : ℕ
  c0 : ℕ
  c1 : ℕ
  s0 : ℕ
  s1 : ℕ
  /-- the column names of the piece -/
  cs : List ℕ
  /-- the slab run values -/
  xs : ℕ → ℕ
  /-- the vertex of each row -/
  rowv : ℕ → ℕ
  /-- the layers of the rows, and where they start in `LAY` -/
  LS : ℕ → List ℕ
  lo : ℕ → ℕ

namespace Sr2h2qcfw2PcData

variable (d : Sr2h2qcfw2PcData)

/-- The number of columns. -/
def J : ℕ := d.cs.length
theorem J_def : d.J = d.cs.length := rfl
/-- The start of the column chunk. -/
def st : ℕ := (d.cc / 2) * d.bC
/-- The length of the slab run. -/
def sCnt : ℕ := d.s1 - d.s0
/-- The slab half. -/
def par : ℕ := d.cc % 2
/-- The slab. -/
def slab : List ℕ := sr2h2qcfw2Filt d.xs (fun i => i % 2) d.par d.sCnt

end Sr2h2qcfw2PcData

namespace Sr2h2qcfw2Glob

variable {lim : Limits} (G : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData)

/-- The environment of the piece. -/
def ek : Sr2h2qcfw2Env lim := G.e.withJ d.cs
@[simp] theorem ek_RD : (G.ek d).RD = G.e.RD := rfl
@[simp] theorem ek_nSub : (G.ek d).nSub = G.e.nSub := rfl
@[simp] theorem ek_PCL : (G.ek d).PCL = G.e.PCL := rfl
@[simp] theorem ek_PH : (G.ek d).PH = G.e.PH := rfl
@[simp] theorem ek_ORIG : (G.ek d).ORIG = G.e.ORIG := rfl
@[simp] theorem ek_MW : (G.ek d).MW = G.e.MW := rfl
@[simp] theorem ek_CO : (G.ek d).CO = G.e.CO := rfl
@[simp] theorem ek_CJ : (G.ek d).CJ = G.e.CJ := rfl
@[simp] theorem ek_JINV : (G.ek d).JINV = G.e.JINV := rfl
@[simp] theorem ek_TJ : (G.ek d).TJ = G.e.TJ := rfl
@[simp] theorem ek_cap : (G.ek d).cap = G.e.cap := rfl
@[simp] theorem ek_n : (G.ek d).n = G.e.n := rfl
@[simp] theorem ek_nRD : (G.ek d).nRD = G.e.nRD := rfl
/-- The incidence records of the piece. -/
def A : List (ℕ × ℕ × ℕ × ℕ) := ((sr2h2qcfw2Fl d.LS d.R).flatMap (G.ek d).recs)
/-- The number of incidences. -/
def nInc : ℕ := (G.A d).length
/-- The offsets. -/
def offs : ℕ → ℕ := sr2h2qcfw2Offs (G.ek d) d.LS
/-- The size of the table. -/
def sz : ℕ := 17 + d.R + (d.R + 1) + 4 * G.nInc d + d.J + d.slab.length
/-- The reserved size (full slab run). -/
def szZ : ℕ := 17 + d.R + (d.R + 1) + 4 * G.nInc d + d.J + d.sCnt

end Sr2h2qcfw2Glob


/-- Layout facts about the global addresses (memory independent), and the facts about `μ0` that do not depend on the piece. -/
structure Sr2h2qcfw2GlobOK {lim : Limits} (G : Sr2h2qcfw2Glob lim) : Prop where
  hKEYS : G.LO ≤ G.KEYS
  hPRW : G.LO ≤ G.PRW
  hLAY : G.LO ≤ G.LAY
  hPAR : G.LO ≤ G.PAR
  hCW : G.LO ≤ G.CW
  hCOFF : G.LO ≤ G.COFF
  hSW : G.LO ≤ G.SW
  hSOFF : G.LO ≤ G.SOFF
  hPRT : G.LO ≤ G.PRT
  hTJ : G.LO ≤ G.e.TJ
  hArr : ∀ x, G.e.Arr x → G.LO ≤ x
  hJINV : G.LO ≤ G.e.JINV
  hArrJ : ∀ x, G.e.Arr x → x < G.e.JINV ∨ G.e.JINV + G.e.n ≤ x
  hmB : G.e.MemB G.μ0
  hj0 : ∀ j < G.e.n, G.μ0 (G.e.JINV + j) = 0
  hLOs : G.LO ≤ lim.space

/-- The memory facts of the piece of key `kk`. -/
structure Sr2h2qcfw2PcFacts {lim : Limits} (G : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData) (kk : ℕ) :
    Prop where
  hkτ : G.μ0 (G.KEYS + 6 * kk) = d.τ
  hkcc : G.μ0 (G.KEYS + 6 * kk + 3) = d.cc
  hkrow : G.μ0 (G.KEYS + 6 * kk + 4) = d.rowLo
  hkR : G.μ0 (G.KEYS + 6 * kk + 5) = d.R
  hp0 : G.μ0 (G.PAR + 10 * d.τ) = d.tail
  hp1 : G.μ0 (G.PAR + 10 * d.τ + 1) = d.N
  hp2 : G.μ0 (G.PAR + 10 * d.τ + 2) = d.f
  hp3 : G.μ0 (G.PAR + 10 * d.τ + 3) = d.ev
  hp4 : G.μ0 (G.PAR + 10 * d.τ + 4) = d.wRed
  hp5 : G.μ0 (G.PAR + 10 * d.τ + 5) = d.s
  hp7 : G.μ0 (G.PAR + 10 * d.τ + 7) = d.bC
  hc0 : G.μ0 (G.COFF + d.τ) = d.c0
  hc1 : G.μ0 (G.COFF + d.τ + 1) = d.c1
  hs0 : G.μ0 (G.SOFF + d.τ) = d.s0
  hs1 : G.μ0 (G.SOFF + d.τ + 1) = d.s1
  hsp : G.KEYS + 6 * kk + 5 < G.e.TJ ∧ G.PAR + 10 * d.τ + 7 < G.e.TJ ∧
    G.COFF + d.τ + 1 < G.e.TJ ∧ G.SOFF + d.τ + 1 < G.e.TJ
  hbd : d.τ ≤ lim.space ∧ d.cc + 1 ≤ lim.space ∧ d.rowLo ≤ lim.space ∧ d.R ≤ lim.space ∧
    d.tail ≤ lim.space ∧ d.N ≤ lim.space ∧ d.f ≤ lim.space ∧ d.ev ≤ lim.space ∧
    d.wRed ≤ lim.space ∧ d.s ≤ lim.space ∧ d.bC ≤ lim.space ∧ d.c0 ≤ lim.space ∧
    d.c1 ≤ lim.space ∧ d.s0 ≤ lim.space ∧ d.s1 ≤ lim.space
  hcle : d.c0 ≤ d.c1
  hst : d.st ≤ d.c1 - d.c0
  hss : d.s0 ≤ d.s1
  hJ : d.J = min d.bC (d.c1 - d.c0 - d.st)
  hcol : ∀ u < d.J, G.μ0 (G.CW + 6 * (d.c0 + d.st + u) + 1) = d.cs.getD u 0
  hnd : d.cs.Nodup
  hlt : ∀ j ∈ d.cs, j < G.e.n
  hxs : ∀ u < d.sCnt, G.μ0 (G.SW + 6 * (d.s0 + u) + 1) = d.xs u
  hprt : ∀ u < d.sCnt, G.μ0 (G.PRT + d.xs u) = ((d.xs u % 2 : ℕ) : ℤ)
  hxw : ∀ u < d.sCnt, d.xs u ≤ lim.space
  hrowv : ∀ i < d.R, G.μ0 (G.PRW + 3 * (d.rowLo + i)) = d.rowv i
  hrows : Sr2h2qcfw2RowsH G.e G.μ0 d.R (G.PRW + 3 * d.rowLo) G.LAY d.LS d.lo
  hRcap : d.R + 1 ≤ G.e.cap
  hcap : ∀ r < d.R, ∀ m < (d.LS r).length,
      ((sr2h2qcfw2Fl d.LS r ++ (d.LS r).take m).flatMap (G.ek d).recs).length +
        ((G.ek d).co ((G.ek d).key ((d.LS r).getD m 0) + 1) -
          (G.ek d).co ((G.ek d).key ((d.LS r).getD m 0))) ≤ G.e.cap
  hAcap : ∀ r ≤ d.R, ((sr2h2qcfw2Fl d.LS r).flatMap (G.ek d).recs).length ≤ G.e.cap
  hCSd : ∀ u < d.J, (G.CW + 6 * (d.c0 + d.st + u) + 1 < G.e.JINV ∨
      G.e.JINV + G.e.n ≤ G.CW + 6 * (d.c0 + d.st + u) + 1) ∧
    G.CW + 6 * (d.c0 + d.st + u) + 1 < G.e.TJ
  hRJ : ∀ r < d.R, (G.PRW + 3 * d.rowLo + 3 * r + 1 < G.e.JINV ∨
        G.e.JINV + G.e.n ≤ G.PRW + 3 * d.rowLo + 3 * r + 1) ∧
      (G.PRW + 3 * d.rowLo + 3 * r + 2 < G.e.JINV ∨ G.e.JINV + G.e.n ≤ G.PRW + 3 * d.rowLo + 3 * r + 2) ∧
      ∀ m < (d.LS r).length, (G.LAY + d.lo r + m < G.e.JINV ∨ G.e.JINV + G.e.n ≤ G.LAY + d.lo r + m)
  hSsp : ∀ u < d.sCnt, G.SW + 6 * (d.s0 + u) + 1 < G.e.TJ ∧ G.PRT + d.xs u < G.e.TJ
  hRsp : ∀ i < d.R, G.PRW + 3 * (d.rowLo + i) < G.e.TJ
  hbase : G.PRW + 3 * d.rowLo ≤ G.e.TJ ∧ G.CW + 6 * (d.c0 + d.st) + 1 ≤ G.e.TJ ∧
    G.SW + 6 * d.s0 + 1 ≤ G.e.TJ


namespace Sr2h2qcfw2Glob

variable {lim : Limits} (G : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData)

/-- The words of the table of a piece written at `F`. -/
def TabW (F : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (μ' F = d.R ∧ μ' (F + 1) = d.J ∧ μ' (F + 2) = (d.slab.length : ℕ) ∧
        μ' (F + 3) = d.tail ∧ μ' (F + 4) = d.N ∧ μ' (F + 5) = d.f ∧ μ' (F + 6) = d.ev ∧
        μ' (F + 7) = d.wRed ∧ μ' (F + 8) = d.s ∧ μ' (F + 9) = ((F + 17 : ℕ) : ℤ) ∧
        μ' (F + 10) = ((F + 17 + d.R : ℕ) : ℤ) ∧
        μ' (F + 11) = ((F + 17 + d.R + (d.R + 1) : ℕ) : ℤ) ∧
        μ' (F + 12) = ((F + 17 + d.R + (d.R + 1) + G.nInc d : ℕ) : ℤ) ∧
        μ' (F + 13) = ((F + 17 + d.R + (d.R + 1) + 2 * G.nInc d : ℕ) : ℤ) ∧
        μ' (F + 14) = ((F + 17 + d.R + (d.R + 1) + 3 * G.nInc d : ℕ) : ℤ) ∧
        μ' (F + 15) = ((F + 17 + d.R + (d.R + 1) + 4 * G.nInc d : ℕ) : ℤ) ∧
        μ' (F + 16) = ((F + 17 + d.R + (d.R + 1) + 4 * G.nInc d + d.J : ℕ) : ℤ)) ∧
  (∀ i < d.R, μ' (F + 17 + i) = d.rowv i) ∧
  (∀ i ≤ d.R, μ' (F + 17 + d.R + i) = G.offs d i) ∧
  (∀ u (hu : u < (G.A d).length),
    μ' (F + 17 + d.R + (d.R + 1) + u) = ((G.A d)[u]).1 ∧
    μ' (F + 17 + d.R + (d.R + 1) + G.nInc d + u) = ((G.A d)[u]).2.1 ∧
    μ' (F + 17 + d.R + (d.R + 1) + 2 * G.nInc d + u) = ((G.A d)[u]).2.2.1 ∧
    μ' (F + 17 + d.R + (d.R + 1) + 3 * G.nInc d + u) = ((G.A d)[u]).2.2.2) ∧
  (∀ u < d.J, μ' (F + 17 + d.R + (d.R + 1) + 4 * G.nInc d + u) = d.cs.getD u 0) ∧
  (∀ i (hi : i < d.slab.length),
    μ' (F + 17 + d.R + (d.R + 1) + 4 * G.nInc d + d.J + i) = d.slab[i])

end Sr2h2qcfw2Glob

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
# Hub planner core, stage F RAM, part W: halving (`ModSr2Hub2PlanQCoreFRamWHalf`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Half` (args `[cc]`): returns `cc / 2` (Light has no division; cost `O(cc)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `1` counter, `2` parity, `3` half. -/
def sr2h2qcfw2Half : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 0) ;;
  Stmt.for 1 (v 0) (.set 2 (k 1 -' v 2) ;; .ite (v 2 =' k 0) (.set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

def sr2h2qcfw2HalfInv (μ : ℕ → ℤ) (cc : ℕ) (j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [(cc : ℤ), j, ((j % 2 : ℕ) : ℤ), ((j / 2 : ℕ) : ℤ)], μ⟩

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfw2Half_round {μ : ℕ → ℤ} {cc j : ℕ} {σ : State} (hj : j < cc)
    (hcw : (cc : ℤ) + 1 ≤ lim.word) (h : sr2h2qcfw2HalfInv μ cc j σ) :
    Ends lim P d (.set 2 (k 1 -' v 2) ;; .ite (v 2 =' k 0) (.set 3 (v 3 +' k 1)) .skip) σ 400
      fun σ' => σ'.loc 1 = ↑j ∧ sr2h2qcfw2HalfInv μ cc (j + 1)
        { loc := Function.update σ'.loc 1 (↑j + 1), mem := σ'.mem } := by
  unfold sr2h2qcfw2HalfInv at h
  subst h
  light_set (((j + 1) % 2 : ℕ) : ℤ)
  light_if hz hn : ((((j + 1) % 2 : ℕ)) : ℤ) = ((0 : ℕ) : ℤ)
  · light_set (((j + 1) / 2 : ℕ) : ℤ)
    unfold sr2h2qcfw2HalfInv
    refine ⟨by simp [setLocal, frame], ?_⟩
    rw [update_frame_setLocal]
    simp only [setLocal]
    push_cast; rfl
  · have hq : ¬ ((j + 1) % 2 = 0) := by intro e; apply hn; exact_mod_cast e
    light_skip
    unfold sr2h2qcfw2HalfInv
    refine ⟨by simp [setLocal, frame], ?_⟩
    rw [update_frame_setLocal]
    simp only [setLocal]
    have e2 : (j + 1) / 2 = j / 2 := by omega
    rw [e2]; push_cast; rfl

/-- Time of `sr2h2qcfw2Half`. -/
def sr2h2qcfw2HalfT (cc : ℕ) : ℕ := cc * 412 + 600

set_option maxHeartbeats 8000000 in
/-- **Halving.** -/
theorem sr2h2qcfw2Half_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2Half) {μ : ℕ → ℤ} {cc : ℕ}
    (hcw : (cc : ℤ) + 1 ≤ lim.word) :
    Meets lim P p d [(cc : ℤ)] μ (sr2h2qcfw2HalfT cc)
      fun r μ' => r = ((cc / 2 : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Half sr2h2qcfw2HalfT
  rw [show frame [(cc : ℤ)] = frame [(cc : ℤ), 0, 0, 0] from (frame_append_zeros _ 3).symm]
  have hm : (cc : ℤ) ≤ lim.word := by omega
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 1) (hi := v 0)
    (T := cc * 412 + 10)
    (Q := fun σ => sr2h2qcfw2HalfInv μ cc cc σ)
    (sr2h2qcfw2HalfInv μ cc) cc (fun _ => 400) ?s ?r ?d ?b hm ?t) ?_ ?_
  case s =>
    unfold sr2h2qcfw2HalfInv
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfw2Half_round hj (by omega) hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl rfl
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ3 rfl
    unfold sr2h2qcfw2HalfInv at *
    light_set (((cc / 2 : ℕ)) : ℤ)
    exact ⟨by simp [setLocal, frame], rfl⟩
  · simp [Expr.cost]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F RAM, part W: minimum (`ModSr2Hub2PlanQCoreFRamWMin`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Min` (args `[a, b]`): returns `min a b`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfw2Min : Stmt := .ite (v 1 <' v 0) (.set 0 (v 1)) .skip

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfw2Min_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2Min) {μ : ℕ → ℤ} {a b : ℕ}
    (ha : (a : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word) :
    Meets lim P p d [(a : ℤ), b] μ 20 fun r μ' => r = ((min a b : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Min
  by_cases h : b < a
  · light_if h1 h2 : (b : ℤ) < a
    · light_set (b : ℤ)
      refine ⟨by simp [setLocal, frame, Nat.min_def, h.le], rfl⟩
    · omega
  · light_if h1 h2 : (b : ℤ) < a
    · omega
    · light_skip
      refine ⟨by simp [frame, Nat.min_def]; omega, rfl⟩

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
# Hub planner core, stage F RAM, part W: one piece (`ModSr2Hub2PlanQCoreFRamWPc`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Pc` (args `[F, KREC, PRW, LAY, RD, PAR, CW, COFF, SW, SOFF, CO, CJ, nSub, PCL, PH, ORIG, MW, JINV, PRT, TJ, cap]`):
reads the key record at `KREC` (`(τ, b, cr, cc, rowLo, rowCnt)`), the tuple parameters, the column chunk `cc / 2` and the slab run, runs the
incidence pass and writes the table of the piece at `F` (`sr2h2qcfw2PcB`). Returns the end of the table.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `21..33` the data of the key, `34..39` the parameters, `40..42` the source addresses, `43` count, `45` parameter record. -/
def sr2h2qcfw2Pc (pHalf pMin pInc pB : ℕ) : Stmt :=
  .set 21 (M (v 1)) ;;
  .set 22 (M (v 1 +' k 3)) ;;
  .set 23 (M (v 1 +' k 4)) ;;
  .set 24 (M (v 1 +' k 5)) ;;
  .call pHalf [v 22] 25 ;;
  .set 26 (v 22 -' v 25 *' k 2) ;;
  .set 45 (v 5 +' v 21 *' k 10) ;;
  .set 27 (M (v 45 +' k 7)) ;;
  .set 34 (M (v 45)) ;;
  .set 35 (M (v 45 +' k 1)) ;;
  .set 36 (M (v 45 +' k 2)) ;;
  .set 37 (M (v 45 +' k 3)) ;;
  .set 38 (M (v 45 +' k 4)) ;;
  .set 39 (M (v 45 +' k 5)) ;;
  .set 28 (M (v 7 +' v 21)) ;;
  .set 29 (M (v 7 +' v 21 +' k 1) -' v 28) ;;
  .set 30 (v 25 *' v 27) ;;
  .set 31 (v 29 -' v 30) ;;
  .call pMin [v 27, v 31] 31 ;;
  .set 32 (M (v 9 +' v 21)) ;;
  .set 33 (M (v 9 +' v 21 +' k 1) -' v 32) ;;
  .set 40 (v 2 +' k 3 *' v 23) ;;
  .set 41 (v 6 +' k 6 *' (v 28 +' v 30) +' k 1) ;;
  .set 42 (v 8 +' k 6 *' v 32 +' k 1) ;;
  .call pInc [v 24, v 40, v 3, v 4, v 12, v 13, v 14, v 15, v 16, v 10, v 11, v 17, v 19, v 20,
    v 41, v 31] 43 ;;
  .call pB [v 0, v 24, v 31, v 43, v 34, v 35, v 36, v 37, v 38, v 39, v 40, v 41, v 42, v 33, v 26,
    v 18, v 19, v 20] 0


/-- The time of one piece. -/
def sr2h2qcfw2PcT {lim : Limits} (G : Sr2h2qcfw2Glob lim) (dd : Sr2h2qcfw2PcData) : ℕ :=
  sr2h2qcfw2HalfT dd.cc + 20 + sr2h2qcfw2IncPassT (G.ek dd) dd.LS dd.R dd.J +
    sr2h2qcfw2PcBT dd.R dd.J (G.nInc dd) dd.sCnt + 2000

theorem Sr2h2qcfw2RowsH.withJ {lim : Limits} {e : Sr2h2qcfw2Env lim} (cs : List ℕ) {μ : ℕ → ℤ}
    {R PRW0 LAY : ℕ} {LS : ℕ → List ℕ} {lo : ℕ → ℕ} (H : Sr2h2qcfw2RowsH e μ R PRW0 LAY LS lo) :
    Sr2h2qcfw2RowsH (e.withJ cs) μ R PRW0 LAY LS lo where
  hR := H.hR
  hspP := H.hspP
  hPo := H.hPo
  hlo := H.hlo
  hcn := H.hcn
  hlay := H.hlay
  hcw := H.hcw
  hlo_le := H.hlo_le


variable {lim : Limits} {P : Program} {d : ℕ}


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
# Part W (binary-search variant): one piece (`ModSr2Hub2PlanQCoreFRamWBsPc`)

Prefix `sr2h2qcfwbs`. The program of a piece is the old `sr2h2qcfw2Pc` (it calls the incidence pass by its index, with the same arguments); only the
procedures behind `pInc` change. The time is `sr2h2qcfwbsPcT`. Extra hypotheses: the columns of the piece are sorted, the cell runs are sorted. Depth `d + 4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of one piece. -/
def sr2h2qcfwbsPcT {lim : Limits} (G : Sr2h2qcfw2Glob lim) (dd : Sr2h2qcfw2PcData) : ℕ :=
  sr2h2qcfw2HalfT dd.cc + 20 + sr2h2qcfwbsIncPassT (G.ek dd) dd.cs dd.LS dd.R +
    sr2h2qcfw2PcBT dd.R dd.J (G.nInc dd) dd.sCnt + 2000

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 64000000 in
theorem sr2h2qcfwbsPc_meets {p pHalf pMin pInc pB pJ pRows pLay pLB pCopy pSlab pHdr : ℕ}
    (hp : P[p]? = some (sr2h2qcfw2Pc pHalf pMin pInc pB))
    (hpH : P[pHalf]? = some sr2h2qcfw2Half) (hpM : P[pMin]? = some sr2h2qcfw2Min)
    (hpI : P[pInc]? = some (sr2h2qcfwbsIncPass pJ pRows)) (hpJ : P[pJ]? = some sr2h2qcfw2JSet)
    (hpR : P[pRows]? = some (sr2h2qcfwbsRows pLay)) (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hpB : P[pB]? = some (sr2h2qcfw2PcB pCopy pSlab pHdr)) (hpC : P[pCopy]? = some sr2h2qcfw2Copy)
    (hpS : P[pSlab]? = some sr2h2qcfw2SlabF) (hpHd : P[pHdr]? = some sr2h2qcfw2Hdr)
    (hd : d + 4 ≤ lim.depth)
    {G : Sr2h2qcfw2Glob lim} (hG : Sr2h2qcfw2GlobOK G) {dd : Sr2h2qcfw2PcData} {kk : ℕ}
    (hf : Sr2h2qcfw2PcFacts G dd kk) (hS : dd.cs.Pairwise (· < ·))
    (hrunS : ∀ idx < G.e.nRD, ((G.ek dd).run idx).Pairwise (· ≤ ·)) {μ : ℕ → ℤ}
    (hag : ∀ x, G.LO ≤ x → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) → μ x = G.μ0 x)
    {F KR : ℕ} (hKR : KR = G.KEYS + 6 * kk) (hF : F + G.szZ dd ≤ G.LO) :
    Meets lim P p d [(F : ℤ), (KR : ℤ), G.PRW, G.LAY, G.e.RD, G.PAR, G.CW, G.COFF,
      G.SW, G.SOFF, G.e.CO, G.e.CJ, G.e.nSub, G.e.PCL, G.e.PH, G.e.ORIG, G.e.MW, G.e.JINV, G.PRT,
      G.e.TJ, G.e.cap] μ (sr2h2qcfwbsPcT G dd) fun r μ' =>
      r = ((F + G.sz dd : ℕ) : ℤ) ∧ G.TabW dd F μ' ∧
        ∀ x, (x < F ∨ F + G.sz dd ≤ x) → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Pc sr2h2qcfwbsPcT
  have hsw := G.e.hsw
  have hw := G.e.hword
  have hwnn : (0 : ℤ) ≤ ((G.e).n : ℤ) * (G.e).nSub := by positivity
  have hspW := G.e.spW
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hf.hsp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := hf.hbd
  have hLOs := hG.hLOs
  have hkLO := hG.hKEYS
  have hμτ : μ (G.KEYS + 6 * kk) = dd.τ := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hkτ
  have hμcc : μ (G.KEYS + 6 * kk + 3) = dd.cc := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hkcc
  have hμrow : μ (G.KEYS + 6 * kk + 4) = dd.rowLo := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hkrow
  have hμR : μ (G.KEYS + 6 * kk + 5) = dd.R := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hkR
  have hτT : μ KR = dd.τ := by
    rw [hKR]; exact hμτ
  have hccT : μ (((KR : ℤ) + 3).toNat) = dd.cc := by
    rw [show ((KR : ℤ) + 3).toNat = G.KEYS + 6 * kk + 3 by omega]; exact hμcc
  have hrowT : μ (((KR : ℤ) + 4).toNat) = dd.rowLo := by
    rw [show ((KR : ℤ) + 4).toNat = G.KEYS + 6 * kk + 4 by omega]; exact hμrow
  have hRT : μ (((KR : ℤ) + 5).toNat) = dd.R := by
    rw [show ((KR : ℤ) + 5).toNat = G.KEYS + 6 * kk + 5 by omega]; exact hμR
  ram_light_begin
  ram_light_set (dd.τ : ℤ) using hτT
  ram_light_set (dd.cc : ℤ) using hccT
  ram_light_set (dd.rowLo : ℤ) using hrowT
  ram_light_set (dd.R : ℤ) using hRT
  have hccw : (dd.cc : ℤ) + 1 ≤ lim.word := by omega
  ram_light_call (sr2h2qcfw2Half_meets (d := d + 1) hpH (μ := μ) (cc := dd.cc) hccw)
    using sr2h2qcfw2PcT with r1 μ1 ⟨hr1, hμ1⟩
  subst hμ1
  ram_light_set ((dd.cc % 2 : ℕ) : ℤ) using hr1, sr2h2qcfw2PcT
  ram_light_set (((G.PAR + 10 * dd.τ : ℕ)) : ℤ) using sr2h2qcfw2PcT
  have hPAR := hG.hPAR
  have hpm : ∀ c, c ≤ 7 → μ1 (G.PAR + 10 * dd.τ + c) = G.μ0 (G.PAR + 10 * dd.τ + c) := fun c hc =>
    hag _ (by omega) (Or.inl (by omega))
  have hldA : ∀ c : ℕ, μ1 (((((G.PAR + 10 * dd.τ : ℕ)) : ℤ) + c).toNat) = μ1 (G.PAR + 10 * dd.τ + c) := fun c => by
    rw [show (((G.PAR + 10 * dd.τ : ℕ) : ℤ) + c).toNat = G.PAR + 10 * dd.τ + c by omega]
  have hldB : ∀ c : ℕ, μ1 (((G.PAR : ℤ) + 10 * dd.τ + c).toNat) = μ1 (G.PAR + 10 * dd.τ + c) := fun c => by
    rw [show (((G.PAR : ℤ) + 10 * dd.τ + c).toNat) = G.PAR + 10 * dd.τ + c by omega]
  have hb7 : μ1 (G.PAR + 10 * dd.τ + 7) = dd.bC := by rw [hpm 7 (by omega)]; exact hf.hp7
  have hb0 : μ1 (G.PAR + 10 * dd.τ) = dd.tail := by
    have := hpm 0 (by omega); simp only [add_zero] at this; rw [this]; exact hf.hp0
  have hb1 : μ1 (G.PAR + 10 * dd.τ + 1) = dd.N := by rw [hpm 1 (by omega)]; exact hf.hp1
  have hb2 : μ1 (G.PAR + 10 * dd.τ + 2) = dd.f := by rw [hpm 2 (by omega)]; exact hf.hp2
  have hb3 : μ1 (G.PAR + 10 * dd.τ + 3) = dd.ev := by rw [hpm 3 (by omega)]; exact hf.hp3
  have hb4 : μ1 (G.PAR + 10 * dd.τ + 4) = dd.wRed := by rw [hpm 4 (by omega)]; exact hf.hp4
  have hb5 : μ1 (G.PAR + 10 * dd.τ + 5) = dd.s := by rw [hpm 5 (by omega)]; exact hf.hp5
  have hl7 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 7).toNat) = dd.bC := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 7).toNat = G.PAR + 10 * dd.τ + 7 by omega]; exact hb7
  have hl0 : μ1 (((G.PAR : ℤ) + 10 * dd.τ).toNat) = dd.tail := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ).toNat = G.PAR + 10 * dd.τ by omega]; exact hb0
  have hl1 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 1).toNat) = dd.N := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 1).toNat = G.PAR + 10 * dd.τ + 1 by omega]; exact hb1
  have hl2 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 2).toNat) = dd.f := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 2).toNat = G.PAR + 10 * dd.τ + 2 by omega]; exact hb2
  have hl3 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 3).toNat) = dd.ev := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 3).toNat = G.PAR + 10 * dd.τ + 3 by omega]; exact hb3
  have hl4 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 4).toNat) = dd.wRed := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 4).toNat = G.PAR + 10 * dd.τ + 4 by omega]; exact hb4
  have hl5 : μ1 (((G.PAR : ℤ) + 10 * dd.τ + 5).toNat) = dd.s := by
    rw [show ((G.PAR : ℤ) + 10 * dd.τ + 5).toNat = G.PAR + 10 * dd.τ + 5 by omega]; exact hb5
  ram_light_set (dd.bC : ℤ) using hl7, sr2h2qcfw2PcT
  ram_light_set (dd.tail : ℤ) using hl0, sr2h2qcfw2PcT
  ram_light_set (dd.N : ℤ) using hl1, sr2h2qcfw2PcT
  ram_light_set (dd.f : ℤ) using hl2, sr2h2qcfw2PcT
  ram_light_set (dd.ev : ℤ) using hl3, sr2h2qcfw2PcT
  ram_light_set (dd.wRed : ℤ) using hl4, sr2h2qcfw2PcT
  ram_light_set (dd.s : ℤ) using hl5, sr2h2qcfw2PcT
  have hcoff := hG.hCOFF
  have hsoff := hG.hSOFF
  have hc0' : μ1 (G.COFF + dd.τ) = dd.c0 := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hc0
  have hc1' : μ1 (G.COFF + dd.τ + 1) = dd.c1 := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hc1
  have hs0' : μ1 (G.SOFF + dd.τ) = dd.s0 := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hs0
  have hs1' : μ1 (G.SOFF + dd.τ + 1) = dd.s1 := by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hf.hs1
  have hc1T : μ1 (((G.COFF : ℤ) + dd.τ + 1).toNat) = dd.c1 := by
    rw [show ((G.COFF : ℤ) + dd.τ + 1).toNat = G.COFF + dd.τ + 1 by omega]; exact hc1'
  have hs1T : μ1 (((G.SOFF : ℤ) + dd.τ + 1).toNat) = dd.s1 := by
    rw [show ((G.SOFF : ℤ) + dd.τ + 1).toNat = G.SOFF + dd.τ + 1 by omega]; exact hs1'
  have hstd : dd.st = dd.cc / 2 * dd.bC := rfl
  have hcle := hf.hcle
  have hst := hf.hst
  ram_light_set (dd.c0 : ℤ) using hc0', sr2h2qcfw2PcT
  ram_light_set ((dd.c1 - dd.c0 : ℕ) : ℤ) using hc1T, sr2h2qcfw2PcT
  have hmul2 : ((dd.cc : ℤ) / 2) * (dd.bC : ℤ) = (dd.st : ℤ) := by rw [hstd]; push_cast; rfl
  ram_light_set ((dd.st : ℕ) : ℤ) using hr1, hmul2, sr2h2qcfw2PcT
  ram_light_set ((dd.c1 - dd.c0 - dd.st : ℕ) : ℤ) using sr2h2qcfw2PcT
  obtain ⟨hba1, hba2, hba3⟩ := hf.hbase
  have hbw : (dd.bC : ℤ) ≤ lim.word := by omega
  have hJw : ((dd.c1 - dd.c0 - dd.st : ℕ) : ℤ) ≤ lim.word := by omega
  ram_light_call (sr2h2qcfw2Min_meets (d := d + 1) hpM (μ := μ1) (a := dd.bC) (b := dd.c1 - dd.c0 - dd.st)
    hbw hJw) using sr2h2qcfw2PcT with r2 μ2 ⟨hr2, hμ2⟩
  rw [hμ2]
  have hJe : ((min dd.bC (dd.c1 - dd.c0 - dd.st) : ℕ) : ℤ) = (dd.J : ℤ) := by rw [hf.hJ]
  rw [hJe] at hr2
  have hr2' : r2 = ((dd.cs.length : ℕ) : ℤ) := hr2
  subst hr2'
  have hs0T : μ1 (((G.SOFF : ℤ) + dd.τ).toNat) = dd.s0 := by
    rw [show ((G.SOFF : ℤ) + dd.τ).toNat = G.SOFF + dd.τ by omega]; exact hs0'
  ram_light_set (dd.s0 : ℤ) using hs0T, sr2h2qcfw2PcT
  ram_light_set ((dd.s1 - dd.s0 : ℕ) : ℤ) using hs1T, hf.hss, sr2h2qcfw2PcT
  ram_light_set ((G.PRW + 3 * dd.rowLo : ℕ) : ℤ) using sr2h2qcfw2PcT
  ram_light_set ((G.CW + 6 * (dd.c0 + dd.st) + 1 : ℕ) : ℤ) using hmul2, sr2h2qcfw2PcT
  ram_light_set ((G.SW + 6 * dd.s0 + 1 : ℕ) : ℤ) using sr2h2qcfw2PcT
  -- the incidence pass
  have hdLO := hG.hTJ
  have hFlo : F + G.szZ dd ≤ G.LO := hF
  have hszZ : G.szZ dd = 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt := rfl
  have hRc := hf.hRcap
  have hArrμ : ∀ x, G.e.Arr x → μ1 x = G.μ0 x := fun x hx =>
    hag _ (hG.hArr x hx) (G.e.arr_tmp hx)
  have hmB1 : (G.ek dd).MemB μ1 := Sr2h2qcfw2Env.MemB.transfer hG.hmB hArrμ
  have hj01 : ∀ j < (G.ek dd).n, μ1 ((G.ek dd).JINV + j) = 0 := fun j hj => by
    have hdJ := G.e.dJ
    have hjl := hG.hJINV
    have : μ1 (G.e.JINV + j) = G.μ0 (G.e.JINV + j) := hag _ (by simp at hj ⊢; omega) (by
      simp at hj ⊢; omega)
    simpa [this] using hG.hj0 j hj
  have hcsA : ∀ u < dd.cs.length, μ1 ((G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u) =
      ((dd.cs.getD u 0 : ℕ) : ℤ) := by
    intro u hu
    have h1 := hf.hCSd u hu
    have hh : G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u = G.CW + 6 * (dd.c0 + dd.st + u) + 1 := by ring
    have := hG.hCW
    rw [hh, hag _ (by omega) (Or.inl h1.2)]
    exact hf.hcol u hu
  have hCSd' : ∀ u < dd.cs.length, ((G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u < (G.ek dd).JINV ∨
        (G.ek dd).JINV + (G.ek dd).n ≤ (G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u) ∧
      ((G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u < (G.ek dd).TJ ∨
        (G.ek dd).TJ + 5 * (G.ek dd).cap ≤ (G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u) ∧
      (G.CW + 6 * (dd.c0 + dd.st) + 1) + 6 * u < lim.space := by
    intro u hu
    have h1 := hf.hCSd u hu
    have hh : G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u = G.CW + 6 * (dd.c0 + dd.st + u) + 1 := by ring
    rw [hh]
    refine ⟨h1.1, Or.inl h1.2, ?_⟩
    have := h1.2; omega
  have hRows1 : Sr2h2qcfw2RowsH G.e μ1 dd.R (G.PRW + 3 * dd.rowLo) G.LAY dd.LS dd.lo := by
    refine hf.hrows.transfer fun r hr => ?_
    have hPo := hf.hrows.hPo
    have hly := hf.hrows.hlay r hr
    have hPRW := hG.hPRW
    have hLAY := hG.hLAY
    refine ⟨hag _ (by omega) (hPo _ (by omega) (by omega)), hag _ (by omega) (hPo _ (by omega) (by omega)),
      fun m hm => hag _ (by have := hly m hm; omega) (hly m hm).2.1⟩
  ram_light_call (sr2h2qcfwbsIncPass_meets (d := d + 1) (pLB := pLB) (e := G.ek dd) (μ := μ1) (cs := dd.cs)
    (CSRC := G.CW + 6 * (dd.c0 + dd.st) + 1) (R := dd.R) (PRW0 := G.PRW + 3 * dd.rowLo)
    (LAY := G.LAY) (LS := dd.LS) (lo := dd.lo) hpI hpJ hpR hL hPB (by omega) hf.hnd hf.hlt hS hrunS
    (G.e.withJ_jinv dd.cs hf.hnd hf.hlt) hmB1 hj01 (fun x hx => hG.hArrJ x hx) hcsA hCSd'
    (Sr2h2qcfw2RowsH.withJ dd.cs hRows1) hf.hRJ hf.hcap hf.hAcap)
    using sr2h2qcfwbsPcT, sr2h2qcfwbsIncPassT, Sr2h2qcfw2PcData.J_def with r3 μ3 hpost
  obtain ⟨hr3, hrec3, hoff3, hfr3⟩ := hpost
  have hr3' : r3 = ((G.nInc dd : ℕ) : ℤ) := hr3
  subst hr3'
  have hspW' := G.e.spW
  have hPRW := hG.hPRW
  have hPRT := hG.hPRT
  have hCW := hG.hCW
  have hSW := hG.hSW
  have hnc : G.nInc dd ≤ G.e.cap := hf.hAcap dd.R le_rfl
  have h30 : (30 : ℤ) ≤ lim.word := by omega
  have hLOT := hG.hTJ
  have hfrT : ∀ x, x < G.e.TJ → μ3 x = μ1 x := fun x hx => hfr3 x (Or.inl hx)
  have hm3 : ∀ x, G.LO ≤ x → x < G.e.TJ → μ3 x = G.μ0 x := fun x h1 h2 => by
    rw [hfrT x h2]; exact hag _ h1 (Or.inl h2)
  obtain ⟨hba1', hba2', hba3'⟩ := hf.hbase
  have hZe : F + 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt ≤ G.LO := by omega
  have hZR : ∀ i < dd.R, F + 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt ≤
      G.PRW + 3 * dd.rowLo + 3 * i ∧ G.PRW + 3 * dd.rowLo + 3 * i < lim.space := fun i hi => by
    have := hf.hRsp i hi; omega
  have hZC : ∀ u < dd.J, F + 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt ≤
      G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u ∧ G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u < lim.space :=
    fun u hu => by
      have h1 := hf.hCSd u hu
      have hh : G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u = G.CW + 6 * (dd.c0 + dd.st + u) + 1 := by ring
      rw [hh]; have := h1.2; omega
  have hZS : ∀ u < dd.sCnt, F + 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt ≤
      G.SW + 6 * dd.s0 + 1 + 6 * u ∧ F + 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.sCnt ≤
      G.PRT + dd.xs u ∧ G.SW + 6 * dd.s0 + 1 + 6 * u < lim.space ∧ G.PRT + dd.xs u < lim.space :=
    fun u hu => by
      have h1 := hf.hSsp u hu
      have hh : G.SW + 6 * dd.s0 + 1 + 6 * u = G.SW + 6 * (dd.s0 + u) + 1 := by ring
      rw [hh]; have := h1.1; have := h1.2; omega
  have hrowv3 : ∀ i < dd.R, μ3 (G.PRW + 3 * dd.rowLo + 3 * i) = dd.rowv i := fun i hi => by
    have hh : G.PRW + 3 * dd.rowLo + 3 * i = G.PRW + 3 * (dd.rowLo + i) := by ring
    have := hf.hRsp i hi
    rw [hh, hm3 _ (by omega) (by omega)]; exact hf.hrowv i hi
  have hcol3 : ∀ u < dd.J, μ3 (G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u) = ((dd.cs.getD u 0 : ℕ) : ℤ) :=
    fun u hu => by
      have h1 := hf.hCSd u hu
      have hh : G.CW + 6 * (dd.c0 + dd.st) + 1 + 6 * u = G.CW + 6 * (dd.c0 + dd.st + u) + 1 := by ring
      rw [hh, hm3 _ (by omega) h1.2]; exact hf.hcol u hu
  have hx3 : ∀ u < dd.sCnt, μ3 (G.SW + 6 * dd.s0 + 1 + 6 * u) = ((dd.xs u : ℕ) : ℤ) := fun u hu => by
    have h1 := hf.hSsp u hu
    have hh : G.SW + 6 * dd.s0 + 1 + 6 * u = G.SW + 6 * (dd.s0 + u) + 1 := by ring
    rw [hh, hm3 _ (by omega) h1.1]; exact hf.hxs u hu
  have hpr3 : ∀ u < dd.sCnt, μ3 (G.PRT + dd.xs u) = (((fun i : ℕ => i % 2) (dd.xs u) : ℕ) : ℤ) :=
    fun u hu => by
      have h1 := hf.hSsp u hu
      rw [hm3 _ (by omega) h1.2]; exact hf.hprt u hu
  have hpw : dd.tail ≤ lim.word ∧ dd.N ≤ lim.word ∧ dd.f ≤ lim.word ∧ dd.ev ≤ lim.word ∧
      dd.wRed ≤ lim.word ∧ dd.s ≤ lim.word := by omega
  have hcall := (sr2h2qcfw2PcB_meets (d := d + 1) (μ := μ3) (F := F) (R := dd.R) (J := dd.J)
    (nInc := G.nInc dd) (tail := dd.tail) (N := dd.N) (f := dd.f) (e := dd.ev) (wRed := dd.wRed)
    (s := dd.s) (PRW0 := G.PRW + 3 * dd.rowLo) (CSRC := G.CW + 6 * (dd.c0 + dd.st) + 1)
    (SSRC := G.SW + 6 * dd.s0 + 1) (sCnt := dd.sCnt) (par := dd.par) (PRT := G.PRT) (TJ := G.e.TJ)
    (cap := G.e.cap) (rowv := dd.rowv) (offs := G.offs dd) (A := G.A dd)
    (col := fun u => dd.cs.getD u 0) (xs := dd.xs) (prt := fun i => i % 2)
    hpB hpC hpS hpHd (by omega) hsw h30 hrowv3 (fun i hi => hoff3 i hi) rfl hrec3 hcol3 hx3 hpr3
    hZR (by omega) hspW' hnc hRc hZC hZS (fun u hu => by have := hf.hxw u hu; omega) hpw)
  have hsC : dd.sCnt = dd.s1 - dd.s0 := rfl
  have hpar : dd.par = dd.cc % 2 := rfl
  ram_light_call hcall
    using sr2h2qcfwbsPcT, sr2h2qcfwbsIncPassT, Sr2h2qcfw2PcData.J_def, hsC, hpar with r4 μ4 ⟨hr4, htab, hrw4, hoff4, hA4, hc4, hs4', hfr4⟩
  have hszd : G.sz dd = 17 + dd.R + (dd.R + 1) + 4 * G.nInc dd + dd.J + dd.slab.length := rfl
  have hsl : (sr2h2qcfw2Filt dd.xs (fun i => i % 2) dd.par dd.sCnt).length = dd.slab.length := rfl
  refine ⟨?_, ⟨htab, hrw4, hoff4, hA4, hc4, hs4'⟩, fun x hx1 hx2 => ?_⟩
  · simp [frame, setLocal]
    rw [hr4, hszd, hsl]; push_cast; ring
  · dsimp only
    rw [hfr4 x (by omega), hfr3 x hx2]
  ram_time? []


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
# Hub planner core, stage F RAM, part W: the reserved size of a table (`ModSr2Hub2PlanQCoreFRamWSz`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Sz1` (args `[pt, n]`): reads the header of the piece table at `pt` (`R, J, I`, the `INC_OFF` pointer, `nInc = INC_OFF[R]`)
and returns `64 * (nInc + R J + R I + J I + R + J + I + n + 1)` (`sr2h2rPcSz`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `2` R, `3` J, `4` I, `5` nInc, `6` INC_OFF, `7` accumulator. -/
def sr2h2qcfw2Sz1 : Stmt :=
  .set 2 (M (v 0)) ;;
  .set 3 (M (v 0 +' k 1)) ;;
  .set 4 (M (v 0 +' k 2)) ;;
  .set 6 (M (v 0 +' k 10)) ;;
  .set 5 (M (v 6 +' v 2)) ;;
  .set 7 (v 5 +' v 2 *' v 3) ;;
  .set 7 (v 7 +' v 2 *' v 4) ;;
  .set 7 (v 7 +' v 3 *' v 4) ;;
  .set 7 (v 7 +' v 2 +' v 3 +' v 4 +' v 1 +' k 1) ;;
  .set 0 (v 7 *' k 64)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfw2Sz1_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2Sz1) {μ : ℕ → ℤ}
    {pt n R J I nInc ioff : ℕ} (hR : μ pt = R) (hJ : μ (pt + 1) = J) (hI : μ (pt + 2) = I)
    (hio : μ (pt + 10) = ioff) (hn : μ (ioff + R) = nInc) (hsp : ioff + R < lim.space)
    (hsp2 : pt + 10 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : sr2h2rPcSz nInc R J I n ≤ lim.word) (hioff : ioff ≤ lim.word) :
    Meets lim P p d [(pt : ℤ), n] μ 200 fun r μ' =>
      r = ((sr2h2rPcSz nInc R J I n : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2Sz1
  have e1 : μ (((pt : ℤ) + 1).toNat) = J := by
    rw [show ((pt : ℤ) + 1).toNat = pt + 1 by omega]; exact hJ
  have e2 : μ (((pt : ℤ) + 2).toNat) = I := by
    rw [show ((pt : ℤ) + 2).toNat = pt + 2 by omega]; exact hI
  have e10 : μ (((pt : ℤ) + 10).toNat) = ioff := by
    rw [show ((pt : ℤ) + 10).toNat = pt + 10 by omega]; exact hio
  unfold sr2h2rPcSz at hw ⊢
  have hP1 : R * J ≤ nInc + R * J + R * I + J * I + R + J + I + n + 1 := by omega
  light_set (R : ℤ) using hR
  light_set (J : ℤ) using e1
  light_set (I : ℤ) using e2
  light_set (ioff : ℤ) using e10
  light_set (nInc : ℤ) using hn
  light_set ((nInc + R * J : ℕ) : ℤ)
  light_set ((nInc + R * J + R * I : ℕ) : ℤ)
  light_set ((nInc + R * J + R * I + J * I : ℕ) : ℤ)
  light_set ((nInc + R * J + R * I + J * I + R + J + I + n + 1 : ℕ) : ℤ)
  light_set ((64 * (nInc + R * J + R * I + J * I + R + J + I + n + 1) : ℕ) : ℤ)
  refine ⟨by simp [frame, setLocal], rfl⟩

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
# Hub planner core, stage F RAM, part W: the parity table (`ModSr2Hub2PlanQCoreFRamWPar`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2ParB` (args `[n, PRT]`): `PRT[i] := i % 2` for `i < n` (Light has no division).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `2` counter, `3` flag. -/
def sr2h2qcfw2ParB : Stmt :=
  Stmt.for 2 (v 0) (.store (v 1 +' v 2) (v 3) ;; .set 3 (k 1 -' v 3)) ;; .set 0 (k 0)

def sr2h2qcfw2ParInv (μ : ℕ → ℤ) (n PRT : ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame [(n : ℤ), PRT, j, ((j % 2 : ℕ) : ℤ)], μc⟩ ∧
    (∀ i < j, μc (PRT + i) = ((i % 2 : ℕ) : ℤ)) ∧ ∀ x, (x < PRT ∨ PRT + j ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfw2ParB_round {μ : ℕ → ℤ} {n PRT j : ℕ} {σ : State} (hj : j < n)
    (hsp : PRT + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word)
    (h : sr2h2qcfw2ParInv μ n PRT j σ) :
    Ends lim P d (.store (v 1 +' v 2) (v 3) ;; .set 3 (k 1 -' v 3)) σ 400 fun σ' =>
      σ'.loc 2 = ↑j ∧ sr2h2qcfw2ParInv μ n PRT (j + 1)
        { loc := Function.update σ'.loc 2 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, h1', h2⟩ := h
  light_store (PRT + j) (((j % 2 : ℕ)) : ℤ)
  light_set (((j + 1) % 2 : ℕ) : ℤ)
  refine ⟨by simp [setLocal, frame], Function.update μc (PRT + j) ((j % 2 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]; simp [setLocal]
  · intro i hi
    by_cases e : i = j
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; exact h1' i (by omega)
  · intro x hx
    rw [Function.update_of_ne (by omega)]; exact h2 x (by omega)

/-- Time of `sr2h2qcfw2ParB`. -/
def sr2h2qcfw2ParBT (n : ℕ) : ℕ := n * 412 + 100

set_option maxHeartbeats 8000000 in
/-- **The parity table.** -/
theorem sr2h2qcfw2ParB_meets {p : ℕ} (hp : P[p]? = some sr2h2qcfw2ParB)
    {μ : ℕ → ℤ} {n PRT : ℕ} (hsp : PRT + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), PRT] μ (sr2h2qcfw2ParBT n)
      fun r μ' => r = 0 ∧ (∀ i < n, μ' (PRT + i) = ((i % 2 : ℕ) : ℤ)) ∧
        ∀ x, (x < PRT ∨ PRT + n ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfw2ParB sr2h2qcfw2ParBT
  rw [show frame [(n : ℤ), PRT] = frame [(n : ℤ), PRT, 0, 0] from (frame_append_zeros _ 2).symm]
  have hm : (n : ℤ) ≤ lim.word := by omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 2) (hi := v 0)
    (T := n * 412 + 10)
    (Q := fun σ => sr2h2qcfw2ParInv μ n PRT n σ)
    (sr2h2qcfw2ParInv μ n PRT) n (fun _ => 400) ?s ?r ?d ?b hm ?t) ?_ ?_
  case s =>
    refine ⟨μ, ?_, fun i hi => absurd hi (by omega), fun x _ => rfl⟩
    simp [setLocal]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfw2ParB_round hj hsp hsw h1 hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case t =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ3 ⟨μc3, rfl, hl3, hfr3⟩
    light_set (0 : ℤ)
    exact ⟨by simp [setLocal], hl3, fun x hx => hfr3 x hx⟩
  · omega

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
# Hub planner core, stage F RAM, part W: stability of a table (`ModSr2Hub2PlanQCoreFRamWTabT`)

Prefix `sr2h2qcfw2`. `Sr2h2qcfw2Glob.TabW_transfer`: the table words of a piece depend only on the cells of `[F, F + sz)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfw2Glob

variable {lim : Limits} (G : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData)

theorem sz_eq : G.sz d = 17 + d.R + (d.R + 1) + 4 * G.nInc d + d.J + d.slab.length := rfl

set_option maxHeartbeats 8000000 in
theorem TabW_transfer {F : ℕ} {μ μ' : ℕ → ℤ} (h : G.TabW d F μ)
    (hag : ∀ x, F ≤ x → x < F + G.sz d → μ' x = μ x) : G.TabW d F μ' := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
    hrv, hof, hA, hc, hs⟩ := h
  rw [sz_eq] at hag
  have hAl : (G.A d).length = G.nInc d := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hag _ (by omega) (by omega)]; exact h0
  · rw [hag _ (by omega) (by omega)]; exact h1
  · rw [hag _ (by omega) (by omega)]; exact h2
  · rw [hag _ (by omega) (by omega)]; exact h3
  · rw [hag _ (by omega) (by omega)]; exact h4
  · rw [hag _ (by omega) (by omega)]; exact h5
  · rw [hag _ (by omega) (by omega)]; exact h6
  · rw [hag _ (by omega) (by omega)]; exact h7
  · rw [hag _ (by omega) (by omega)]; exact h8
  · rw [hag _ (by omega) (by omega)]; exact h9
  · rw [hag _ (by omega) (by omega)]; exact h10
  · rw [hag _ (by omega) (by omega)]; exact h11
  · rw [hag _ (by omega) (by omega)]; exact h12
  · rw [hag _ (by omega) (by omega)]; exact h13
  · rw [hag _ (by omega) (by omega)]; exact h14
  · rw [hag _ (by omega) (by omega)]; exact h15
  · rw [hag _ (by omega) (by omega)]; exact h16
  · intro i hi; rw [hag _ (by omega) (by omega)]; exact hrv i hi
  · intro i hi; rw [hag _ (by omega) (by omega)]; exact hof i hi
  · intro u hu
    obtain ⟨a1, a2, a3, a4⟩ := hA u hu
    rw [hAl] at hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hag _ (by omega) (by omega)]; exact a1
    · rw [hag _ (by omega) (by omega)]; exact a2
    · rw [hag _ (by omega) (by omega)]; exact a3
    · rw [hag _ (by omega) (by omega)]; exact a4
  · intro u hu; rw [hag _ (by omega) (by omega)]; exact hc u hu
  · intro i hi; rw [hag _ (by omega) (by omega)]; exact hs i hi

end Sr2h2qcfw2Glob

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
# Hub planner core, stage F RAM, part W: the loop over the keys (`ModSr2Hub2PlanQCoreFRamWBody`)

Prefix `sr2h2qcfw2`. `sr2h2qcfw2Body pParB pPc pSz` (args `[RE, KEYS, PRW, LAY, RD, PAR, CW, COFF, SW, SOFF, CO, CJ, n, nSub, PCL, PH, ORIG, MW, CNT,
JINV, PRT, TJ, cap]`): builds the parity table `PRT`, writes the piece tables one after the other behind the `PT` table (`sr2h2qcfw2Pc`), accumulates
the reserved sizes (`sr2h2qcfw2Sz1`) and writes the header `[nPc, PTS, FREE0, PEND]` at `RE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `23` nPc, `24` free pointer, `25` key, `26` PTS, `27` sum of the reserved sizes, `28`, `29` scratch. -/
def sr2h2qcfw2Body (pParB pPc pSz : ℕ) : Stmt :=
  .set 23 (M (v 18)) ;;
  .call pParB [v 12, v 20] 29 ;;
  .set 26 (v 0 +' k 4) ;;
  .set 24 (v 26 +' v 23) ;;
  Stmt.for 25 (v 23)
    (.store (v 26 +' v 25) (v 24) ;;
      .call pPc [v 24, v 1 +' v 25 *' k 6, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 13,
        v 14, v 15, v 16, v 17, v 19, v 20, v 21, v 22] 24) ;;
  .set 27 (k 0) ;;
  Stmt.for 25 (v 23)
    (.call pSz [M (v 26 +' v 25), v 12] 28 ;;
      .set 27 (v 27 +' v 28)) ;;
  .store (v 0) (v 23) ;;
  .store (v 0 +' k 1) (v 26) ;;
  .store (v 0 +' k 2) (v 24) ;;
  .store (v 0 +' k 3) (v 24 +' v 27) ;;
  .set 0 (k 0)

namespace Sr2h2qcfw2Glob

variable {lim : Limits} (G : Sr2h2qcfw2Glob lim)

/-- The start of the table of key `k`. -/
def Fk (dd : ℕ → Sr2h2qcfw2PcData) (k : ℕ) : ℕ :=
  G.RE + 4 + G.nPc + ∑ j ∈ Finset.range k, G.sz (dd j)

/-- The reserved sizes of the first `k` pieces. -/
def Res (dd : ℕ → Sr2h2qcfw2PcData) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, sr2h2rPcSz (G.nInc (dd j)) (dd j).R (dd j).J (dd j).slab.length G.e.n


theorem Fk_succ (dd : ℕ → Sr2h2qcfw2PcData) (k : ℕ) : G.Fk dd (k + 1) = G.Fk dd k + G.sz (dd k) := by
  unfold Fk; rw [Finset.sum_range_succ]; ring

theorem Res_succ (dd : ℕ → Sr2h2qcfw2PcData) (k : ℕ) : G.Res dd (k + 1) =
    G.Res dd k + sr2h2rPcSz (G.nInc (dd k)) (dd k).R (dd k).J (dd k).slab.length G.e.n := by
  unfold Res; rw [Finset.sum_range_succ]

theorem sz_le_szZ (d : Sr2h2qcfw2PcData) : G.sz d ≤ G.szZ d := by
  unfold sz szZ
  have : d.slab.length ≤ d.sCnt := sr2h2qcfw2Filt_length_le _ _ _ _
  omega

theorem Fk_add_le (dd : ℕ → Sr2h2qcfw2PcData) {k : ℕ} (hk : k < G.nPc) :
    G.Fk dd k + G.szZ (dd k) ≤ G.RE + 4 + G.nPc + ∑ j ∈ Finset.range G.nPc, G.szZ (dd j) := by
  have h1 : ∑ j ∈ Finset.range k, G.sz (dd j) ≤ ∑ j ∈ Finset.range k, G.szZ (dd j) :=
    Finset.sum_le_sum fun j _ => G.sz_le_szZ _
  have h2 : ∑ j ∈ Finset.range (k + 1), G.szZ (dd j) ≤ ∑ j ∈ Finset.range G.nPc, G.szZ (dd j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ] at h2
  unfold Fk
  omega

theorem Res_mono (dd : ℕ → Sr2h2qcfw2PcData) {i j : ℕ} (h : i ≤ j) : G.Res dd i ≤ G.Res dd j := by
  unfold Res
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem Fk_ge (dd : ℕ → Sr2h2qcfw2PcData) (k : ℕ) : G.RE + 4 + G.nPc ≤ G.Fk dd k := by
  unfold Fk; omega

theorem Fk_mono (dd : ℕ → Sr2h2qcfw2PcData) {i j : ℕ} (h : i ≤ j) : G.Fk dd i ≤ G.Fk dd j := by
  unfold Fk
  have := Finset.sum_le_sum_of_subset (f := fun k => G.sz (dd k)) (Finset.range_mono h)
  omega

theorem Fk_le_szZ (dd : ℕ → Sr2h2qcfw2PcData) {k : ℕ} (hk : k ≤ G.nPc) :
    G.Fk dd k ≤ G.RE + 4 + G.nPc + ∑ j ∈ Finset.range G.nPc, G.szZ (dd j) := by
  have h1 : ∑ j ∈ Finset.range k, G.sz (dd j) ≤ ∑ j ∈ Finset.range k, G.szZ (dd j) :=
    Finset.sum_le_sum fun j _ => G.sz_le_szZ _
  have h2 : ∑ j ∈ Finset.range k, G.szZ (dd j) ≤ ∑ j ∈ Finset.range G.nPc, G.szZ (dd j) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  unfold Fk; omega

/-- The arguments of the body. -/
def BL (CNT : ℕ) : List ℤ :=
  [(G.RE : ℤ), G.KEYS, G.PRW, G.LAY, G.e.RD, G.PAR, G.CW, G.COFF, G.SW, G.SOFF, G.e.CO, G.e.CJ,
    G.e.n, G.e.nSub, G.e.PCL, G.e.PH, G.e.ORIG, G.e.MW, CNT, G.e.JINV, G.PRT, G.e.TJ, G.e.cap]

end Sr2h2qcfw2Glob

/-- The facts the body needs about the entry memory. -/
structure Sr2h2qcfw2BodyOK {lim : Limits} (G : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData)
    (CNT : ℕ) : Prop where
  hG : Sr2h2qcfw2GlobOK G
  hf : ∀ kk < G.nPc, Sr2h2qcfw2PcFacts G (dd kk) kk
  hCNT : G.μ0 CNT = G.nPc
  hCNTr : G.LO ≤ CNT ∧ CNT < G.e.TJ
  hCNTp : CNT < G.PRT ∨ G.PRT + G.e.n ≤ CNT
  hprtT : ∀ i < G.e.n, G.μ0 (G.PRT + i) = ((i % 2 : ℕ) : ℤ)
  hprtr : G.PRT + G.e.n ≤ G.e.TJ
  hfit : G.RE + 4 + G.nPc + ∑ j ∈ Finset.range G.nPc, G.szZ (dd j) ≤ G.LO
  hPE : G.Fk dd G.nPc + G.Res dd G.nPc ≤ lim.space

section Loop1

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop invariant of the table-building loop. -/
def sr2h2qcfw2BInvA (G : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData) (CNT : ℕ)
    (μP : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame (G.BL CNT ++ [(G.nPc : ℤ), (G.Fk dd j : ℕ), j, ((G.RE + 4 : ℕ) : ℤ), 0, 0, 0]), μc⟩ ∧
    (∀ i < j, μc (G.RE + 4 + i) = ((G.Fk dd i : ℕ) : ℤ)) ∧
    (∀ i < j, G.TabW (dd i) (G.Fk dd i) μc) ∧
    ∀ x, (x < G.RE + 4 ∨ G.Fk dd j ≤ x) → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) → μc x = μP x


/-- The invariant of the summing loop. -/
def sr2h2qcfw2BInvB (G : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData) (CNT : ℕ)
    (μF : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ w : ℤ, σ = ⟨frame (G.BL CNT ++ [(G.nPc : ℤ), (G.Fk dd G.nPc : ℕ), j, ((G.RE + 4 : ℕ) : ℤ),
    (G.Res dd j : ℕ), w, 0]), μF⟩

theorem sr2h2qcfw2BRound2 {pSz : ℕ} (hSz : P[pSz]? = some sr2h2qcfw2Sz1) (hd : d + 2 ≤ lim.depth)
    {G : Sr2h2qcfw2Glob lim} {dd : ℕ → Sr2h2qcfw2PcData} {CNT : ℕ} (hok : Sr2h2qcfw2BodyOK G dd CNT)
    {μF : ℕ → ℤ} (hpt : ∀ i < G.nPc, μF (G.RE + 4 + i) = ((G.Fk dd i : ℕ) : ℤ))
    (htab : ∀ i < G.nPc, G.TabW (dd i) (G.Fk dd i) μF)
    {j : ℕ} {σ : State} (hj : j < G.nPc) (hI : sr2h2qcfw2BInvB G dd CNT μF j σ) :
    Ends lim P d (.call pSz [M (v 26 +' v 25), v 12] 28 ;; .set 27 (v 27 +' v 28)) σ 600
      fun σ' => σ'.loc 25 = j ∧ sr2h2qcfw2BInvB G dd CNT μF (j + 1)
        { loc := Function.update σ'.loc 25 ((j : ℤ) + 1), mem := σ'.mem } := by
  obtain ⟨w, rfl⟩ := hI
  have hsw := G.e.hsw
  have hspace := G.e.spW
  have hPE := hok.hPE
  have hR1 := G.Res_succ dd j
  have hR2 := G.Res_mono dd (i := j + 1) (j := G.nPc) hj
  have hF1 := G.Fk_succ dd j
  have hF2 := G.Fk_mono dd (i := j + 1) (j := G.nPc) hj
  have hF3 := G.Fk_ge dd j
  have hCr := hok.hCNTr
  have hLOs := hok.hG.hLOs
  have hFk := hok.hfit
  have hFz := G.Fk_le_szZ dd (k := G.nPc) le_rfl
  obtain ⟨⟨t0, t1, t2, -, -, -, -, -, -, -, t10, -⟩, -, tof, -, -, -⟩ := htab j hj
  have hn : μF (G.Fk dd j + 17 + (dd j).R + (dd j).R) = ((G.nInc (dd j) : ℕ) : ℤ) := by
    have := tof (dd j).R le_rfl
    exact this
  have hsz : G.sz (dd j) = 17 + (dd j).R + ((dd j).R + 1) + 4 * G.nInc (dd j) + (dd j).J +
      (dd j).slab.length := rfl
  simp only [Sr2h2qcfw2Glob.BL, List.cons_append, List.nil_append]
  have hpj : μF (((G.RE : ℤ) + 4 + j).toNat) = ((G.Fk dd j : ℕ) : ℤ) := by
    rw [show ((G.RE : ℤ) + 4 + j).toNat = G.RE + 4 + j by omega]; exact hpt j hj
  have hcall := sr2h2qcfw2Sz1_meets (lim := lim) (P := P) (d := d + 1) hSz (μ := μF)
    (pt := G.Fk dd j) (n := G.e.n) (R := (dd j).R) (J := (dd j).J) (I := (dd j).slab.length)
    (nInc := G.nInc (dd j)) (ioff := G.Fk dd j + 17 + (dd j).R) t0 t1 t2
    (by rw [t10]) hn (by omega) (by omega) hsw (by omega) (by omega)
  light_call hcall with r μ' ⟨hr, hμ⟩
  subst hμ
  light_set (((G.Res dd j + sr2h2rPcSz (G.nInc (dd j)) (dd j).R (dd j).J (dd j).slab.length G.e.n : ℕ)) : ℤ)
  subst hr
  refine ⟨by simp [frame, setLocal], ((sr2h2rPcSz (G.nInc (dd j)) (dd j).R (dd j).J (dd j).slab.length G.e.n : ℕ) : ℤ), ?_⟩
  rw [update_frame_setLocal]
  simp [setLocal, hR1, Sr2h2qcfw2Glob.BL]

end Loop1

section Main

variable {lim : Limits} {P : Program} {d : ℕ}


end Main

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
# Part W (binary-search variant): the loop over the keys (`ModSr2Hub2PlanQCoreFRamWBsBody`)

Prefix `sr2h2qcfwbs`. The program is the old `sr2h2qcfw2Body`; only the procedures behind `pInc` change. `sr2h2qcfwbsBody_meets` has the same
postcondition as `sr2h2qcfw2Body_meets`, with time `G.bsBodyT dd`, depth `d + 5`, the extra program `pLB` (`P[pLB]? = some sr2h2qcfwbsLB`) and the
extra hypotheses: the column lists `(dd k).cs` are strictly increasing, the cell runs are sorted.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfw2Glob

variable {lim : Limits} (G : Sr2h2qcfw2Glob lim)

/-- The time of the body. -/
def bsBodyT (dd : ℕ → Sr2h2qcfw2PcData) : ℕ :=
  ∑ k ∈ Finset.range G.nPc, (sr2h2qcfwbsPcT G (dd k) + 1100) + sr2h2qcfw2ParBT G.e.n + 3000

end Sr2h2qcfw2Glob

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfwbsBRound1 {pPc pHalf pMin pInc pB pJ pRows pLay pLB pCopy pSlab pHdr : ℕ}
    (hPc : P[pPc]? = some (sr2h2qcfw2Pc pHalf pMin pInc pB))
    (hpH : P[pHalf]? = some sr2h2qcfw2Half) (hpM : P[pMin]? = some sr2h2qcfw2Min)
    (hpI : P[pInc]? = some (sr2h2qcfwbsIncPass pJ pRows)) (hpJ : P[pJ]? = some sr2h2qcfw2JSet)
    (hpR : P[pRows]? = some (sr2h2qcfwbsRows pLay)) (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hpB : P[pB]? = some (sr2h2qcfw2PcB pCopy pSlab pHdr)) (hpC : P[pCopy]? = some sr2h2qcfw2Copy)
    (hpS : P[pSlab]? = some sr2h2qcfw2SlabF) (hpHd : P[pHdr]? = some sr2h2qcfw2Hdr)
    (hd : d + 5 ≤ lim.depth)
    {G : Sr2h2qcfw2Glob lim} {dd : ℕ → Sr2h2qcfw2PcData} {CNT : ℕ} (hok : Sr2h2qcfw2BodyOK G dd CNT)
    (hcsS : ∀ k < G.nPc, (dd k).cs.Pairwise (· < ·))
    (hrunS : ∀ idx < G.e.nRD, (G.e.run idx).Pairwise (· ≤ ·))
    {μP : ℕ → ℤ} (hP : ∀ x, G.LO ≤ x → μP x = G.μ0 x)
    {j : ℕ} {σ : State} (hj : j < G.nPc) (hI : sr2h2qcfw2BInvA G dd CNT μP j σ) :
    Ends lim P d (.store (v 26 +' v 25) (v 24) ;;
      .call pPc [v 24, v 1 +' v 25 *' k 6, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 13,
        v 14, v 15, v 16, v 17, v 19, v 20, v 21, v 22] 24) σ (sr2h2qcfwbsPcT G (dd j) + 400)
      fun σ' => σ'.loc 25 = j ∧ sr2h2qcfw2BInvA G dd CNT μP (j + 1)
        { loc := Function.update σ'.loc 25 ((j : ℤ) + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, hpt, htab, hfr⟩ := hI
  have hFk := hok.hfit
  have hF1 := G.Fk_ge dd j
  have hF2 := G.Fk_add_le dd hj
  have hF3 := G.Fk_le_szZ dd (k := j + 1) (by omega)
  have hG := hok.hG
  have hLOs := hG.hLOs
  have hCr := hok.hCNTr
  have hsw := G.e.hsw
  have hspace := G.e.spW
  have hkS := (hok.hf j hj).hsp.1
  simp only [Sr2h2qcfw2Glob.BL, List.cons_append, List.nil_append]
  light_store (G.RE + 4 + j) ((G.Fk dd j : ℕ) : ℤ)
  have hag1 : ∀ x, G.LO ≤ x → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) →
      Function.update μc (G.RE + 4 + j) ((G.Fk dd j : ℕ) : ℤ) x = G.μ0 x := by
    intro x h1 h2
    rw [Function.update_of_ne (by omega), hfr x (by omega) h2, hP x h1]
  have hcall := sr2h2qcfwbsPc_meets (d := d + 1) hPc hpH hpM hpI hpJ hpR hL hPB hpB hpC hpS hpHd
    (by omega) hG (hok.hf j hj) (hcsS j hj) hrunS hag1 (F := G.Fk dd j) (KR := G.KEYS + 6 * j) rfl (by omega)
  light_call hcall using sr2h2qcfwbsPcT with r μ' ⟨hr, htab', hfr'⟩
  have hFs : G.Fk dd (j + 1) = G.Fk dd j + G.sz (dd j) := G.Fk_succ dd j
  have hFj := G.Fk_mono dd (i := j + 1) (j := G.nPc) hj
  have hFm := G.Fk_le_szZ dd (k := G.nPc) le_rfl
  have hTJ : G.LO < G.e.TJ := by omega
  have hFg := G.Fk_ge dd (j + 1)
  refine ⟨by simp [frame, setLocal], μ', ?_, ?_, ?_, ?_⟩
  · rw [update_frame_setLocal]
    simp [setLocal, hr, hFs, Sr2h2qcfw2Glob.BL]
  · intro i hi
    have hxa : G.RE + 4 + i < G.Fk dd j := by
      have := G.Fk_mono dd (i := j) (j := j) le_rfl
      omega
    rw [hfr' _ (Or.inl hxa) (Or.inl (by omega))]
    by_cases e : i = j
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; exact hpt i (by omega)
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · refine (G.TabW_transfer (dd i) (htab i hi) ?_)
      intro x hx1 hx2
      have h1 := G.Fk_succ dd i
      have h2 := G.Fk_mono dd (i := i + 1) (j := j) hi
      have h3 := G.Fk_ge dd i
      rw [hfr' x (Or.inl (by omega)) (Or.inl (by omega)), Function.update_of_ne (by omega)]
    · exact htab'
  · intro x hx h2
    have hxx : x < G.Fk dd j ∨ G.Fk dd j + G.sz (dd j) ≤ x := by omega
    have h1 := G.Fk_mono dd (i := j) (j := j + 1) (by omega)
    rw [hfr' x hxx h2, Function.update_of_ne (by omega)]
    exact hfr x (by omega) h2

section Main

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The loop over the keys.** -/
theorem sr2h2qcfwbsBody_meets {p pParB pPc pSz pHalf pMin pInc pB pJ pRows pLay pLB pCopy pSlab pHdr : ℕ}
    (hp : P[p]? = some (sr2h2qcfw2Body pParB pPc pSz))
    (hParB : P[pParB]? = some sr2h2qcfw2ParB)
    (hPc : P[pPc]? = some (sr2h2qcfw2Pc pHalf pMin pInc pB))
    (hSz : P[pSz]? = some sr2h2qcfw2Sz1)
    (hpH : P[pHalf]? = some sr2h2qcfw2Half) (hpM : P[pMin]? = some sr2h2qcfw2Min)
    (hpI : P[pInc]? = some (sr2h2qcfwbsIncPass pJ pRows)) (hpJ : P[pJ]? = some sr2h2qcfw2JSet)
    (hpR : P[pRows]? = some (sr2h2qcfwbsRows pLay)) (hL : P[pLay]? = some (sr2h2qcfwbsLay pLB))
    (hPB : P[pLB]? = some sr2h2qcfwbsLB)
    (hpB : P[pB]? = some (sr2h2qcfw2PcB pCopy pSlab pHdr)) (hpC : P[pCopy]? = some sr2h2qcfw2Copy)
    (hpS : P[pSlab]? = some sr2h2qcfw2SlabF) (hpHd : P[pHdr]? = some sr2h2qcfw2Hdr)
    (hd : d + 5 ≤ lim.depth)
    {G : Sr2h2qcfw2Glob lim} {dd : ℕ → Sr2h2qcfw2PcData} {CNT : ℕ} (hok : Sr2h2qcfw2BodyOK G dd CNT)
    (hcsS : ∀ k < G.nPc, (dd k).cs.Pairwise (· < ·))
    (hrunS : ∀ idx < G.e.nRD, (G.e.run idx).Pairwise (· ≤ ·))
    {μ : ℕ → ℤ} (hE : ∀ x, G.LO ≤ x → (x < G.PRT ∨ G.PRT + G.e.n ≤ x) → μ x = G.μ0 x) :
    Meets lim P p d (G.BL CNT) μ (G.bsBodyT dd) fun r μ' =>
      r = 0 ∧ μ' G.RE = G.nPc ∧ μ' (G.RE + 1) = ((G.RE + 4 : ℕ) : ℤ) ∧
        μ' (G.RE + 2) = ((G.Fk dd G.nPc : ℕ) : ℤ) ∧
        μ' (G.RE + 3) = ((G.Fk dd G.nPc + G.Res dd G.nPc : ℕ) : ℤ) ∧
        (∀ k < G.nPc, μ' (G.RE + 4 + k) = ((G.Fk dd k : ℕ) : ℤ)) ∧
        (∀ k < G.nPc, G.TabW (dd k) (G.Fk dd k) μ') ∧
        ∀ x, (x < G.RE ∨ G.Fk dd G.nPc ≤ x) → (x < G.e.TJ ∨ G.e.TJ + 5 * G.e.cap ≤ x) →
          (x < G.PRT ∨ G.PRT + G.e.n ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hsw := G.e.hsw
  have hspace := G.e.spW
  have hG := hok.hG
  have hCr := hok.hCNTr
  have hFk := hok.hfit
  have hPE := hok.hPE
  have hprtr := hok.hprtr
  have hLOs := hG.hLOs
  have hFz := G.Fk_le_szZ dd (k := G.nPc) le_rfl
  have hF0 := G.Fk_ge dd G.nPc
  unfold sr2h2qcfw2Body
  have hnPc : μ CNT = G.nPc := by
    rw [hE _ hCr.1 (by have := hok.hCNTp; omega)]; exact hok.hCNT
  rw [show frame (G.BL CNT) = frame (G.BL CNT ++ List.replicate 7 0) from
    (frame_append_zeros _ 7).symm]
  simp only [Sr2h2qcfw2Glob.BL, List.replicate, List.cons_append, List.nil_append]
  light_set (G.nPc : ℤ) using hnPc, Sr2h2qcfw2Glob.bsBodyT
  have hPar := sr2h2qcfw2ParB_meets (lim := lim) (P := P) (d := d + 1) hParB (μ := μ)
    (n := G.e.n) (PRT := G.PRT) (by omega) hsw (by omega)
  light_call hPar using sr2h2qcfw2ParBT, Sr2h2qcfw2Glob.bsBodyT with r μP ⟨hr, hPt, hPf⟩
  light_set ((G.RE + 4 : ℕ) : ℤ) using Sr2h2qcfw2Glob.bsBodyT, sr2h2qcfw2ParBT
  light_set ((G.Fk dd 0 : ℕ) : ℤ) using Sr2h2qcfw2Glob.bsBodyT, sr2h2qcfw2ParBT, Sr2h2qcfw2Glob.Fk
  subst hr
  have hP : ∀ x, G.LO ≤ x → μP x = G.μ0 x := by
    intro x hx
    by_cases h : x < G.PRT ∨ G.PRT + G.e.n ≤ x
    · rw [hPf x h]; exact hE x hx h
    · obtain ⟨h1, h2⟩ := not_or.mp h
      have e1 := hPt (x - G.PRT) (by omega)
      have e2 := hok.hprtT (x - G.PRT) (by omega)
      rw [show G.PRT + (x - G.PRT) = x by omega] at e1 e2
      rw [e1, e2]
  have hnpw : (G.nPc : ℤ) ≤ lim.word := by omega
  have hA : ∑ j ∈ Finset.range G.nPc, (sr2h2qcfwbsPcT G (dd j) + 1100) =
      ∑ j ∈ Finset.range G.nPc, (sr2h2qcfwbsPcT G (dd j) + 409) + G.nPc * 691 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 25) (hi := v 23)
    (T := ∑ j ∈ Finset.range G.nPc, (sr2h2qcfwbsPcT G (dd j) + 409) + 6)
    (Q := fun σ => sr2h2qcfw2BInvA G dd CNT μP G.nPc σ)
    (sr2h2qcfw2BInvA G dd CNT μP) G.nPc (fun j => sr2h2qcfwbsPcT G (dd j) + 400) ?s ?r ?d ?b hnpw ?t) ?_ ?_
  case s =>
    refine ⟨μP, ?_, fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), fun x _ _ => rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal, Sr2h2qcfw2Glob.BL]
  case r =>
    intro j σ hj hl hI
    exact sr2h2qcfwbsBRound1 hPc hpH hpM hpI hpJ hpR hL hPB hpB hpC hpS hpHd hd hok hcsS hrunS hP hj hI
  case d =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl ⟨μc, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame, Sr2h2qcfw2Glob.BL]⟩
  case t =>
    simp only [Expr.cost]
    have h := Finset.sum_le_sum (s := Finset.range G.nPc)
      (f := fun j => 1 + (sr2h2qcfwbsPcT G (dd j) + 400) + 7)
      (g := fun j => sr2h2qcfwbsPcT G (dd j) + 409) (fun j _ => by omega)
    omega
  · intro σ1 hσ1
    obtain ⟨μF, rfl, hpt, htab, hfr⟩ := hσ1
    have hpt' : ∀ i < G.nPc, μF (G.RE + 4 + i) = ((G.Fk dd i : ℕ) : ℤ) := hpt
    have htab' : ∀ i < G.nPc, G.TabW (dd i) (G.Fk dd i) μF := htab
    light_set (0 : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
    have hnpw2 : (G.nPc : ℤ) ≤ lim.word := hnpw
    refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 25) (hi := v 23)
      (T := G.nPc * 608 + 6)
      (Q := fun σ => sr2h2qcfw2BInvB G dd CNT μF G.nPc σ)
      (sr2h2qcfw2BInvB G dd CNT μF) G.nPc (fun _ => 600) ?s ?r ?d ?b hnpw2 ?t) ?_ ?_
    case s =>
      refine ⟨0, ?_⟩
      rw [update_frame_setLocal]
      simp [setLocal, Sr2h2qcfw2Glob.Res, Sr2h2qcfw2Glob.BL]
    case r =>
      intro j σ hj hl hI
      exact sr2h2qcfw2BRound2 hSz (by omega) hok hpt' htab' hj hI
    case d =>
      intro σ hσ hI
      exact hI
    case b =>
      rintro j σ hj hl ⟨w, rfl⟩
      exact ⟨trivial, by simp [Expr.val, frame, Sr2h2qcfw2Glob.BL]⟩
    case t =>
      simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rintro σ2 ⟨w, rfl⟩
      simp only [Sr2h2qcfw2Glob.BL, List.cons_append, List.nil_append]
      have hA2 := hA
      light_store G.RE (G.nPc : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
      light_store (G.RE + 1) (((G.RE + 4 : ℕ)) : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
      light_store (G.RE + 2) ((G.Fk dd G.nPc : ℕ) : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
      light_store (G.RE + 3) ((G.Fk dd G.nPc + G.Res dd G.nPc : ℕ) : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
      light_set (0 : ℤ) using hA, Sr2h2qcfw2Glob.bsBodyT
      have hFg : ∀ k, G.RE + 4 + G.nPc ≤ G.Fk dd k := fun k => G.Fk_ge dd k
      have hFm : ∀ k, k ≤ G.nPc → G.Fk dd k ≤ G.Fk dd G.nPc := fun k hk => G.Fk_mono dd hk
      refine ⟨by simp [frame, setLocal], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals dsimp only
      · simp
      · simp
      · simp
      · simp
      · intro k hk
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpt' k hk
      · intro k hk
        refine G.TabW_transfer (dd k) (htab' k hk) ?_
        intro x hx1 hx2
        have h1 := G.Fk_succ dd k
        have h2 := hFm (k + 1) hk
        have h3 := hFg k
        simp only [Function.update_of_ne (show x ≠ G.RE + 3 by omega), Function.update_of_ne (show x ≠ G.RE + 2 by omega),
          Function.update_of_ne (show x ≠ G.RE + 1 by omega), Function.update_of_ne (show x ≠ G.RE by omega)]
      · intro x hx h2 h3
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hfr x (by omega) h2, hPf x h3]
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul, List.map, List.sum_cons, List.sum_nil]
      unfold Sr2h2qcfw2Glob.bsBodyT
      omega
  · simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]
    unfold Sr2h2qcfw2Glob.bsBodyT
    omega

end Main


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
# Hub planner core, stage F RAM, part W: slices of the incidence list (`ModSr2Hub2PlanQCoreFRamWTabS`)

Prefix `sr2h2qcfw2`. The incidences of the rows before `i` are a prefix of the incidences of the rows before `R`, and the slice of row `i`
is `(LS i).flatMap recs`.
-/

namespace APSPResearch.Modular.SharedRows

variable {X : Type}

theorem sr2h2qcfw2Fl_prefix (LS : ℕ → List ℕ) {i R : ℕ} (h : i ≤ R) :
    ∃ t, sr2h2qcfw2Fl LS R = sr2h2qcfw2Fl LS i ++ t := by
  induction R, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ LS n, by rw [sr2h2qcfw2Fl_succ, ht, List.append_assoc]⟩

/-- The incidences of the rows before `i`. -/
def sr2h2qcfw2PreI (LS : ℕ → List ℕ) (recs : ℕ → List X) (i : ℕ) : List X :=
  (sr2h2qcfw2Fl LS i).flatMap recs

theorem sr2h2qcfw2PreI_succ (LS : ℕ → List ℕ) (recs : ℕ → List X) (i : ℕ) :
    sr2h2qcfw2PreI LS recs (i + 1) = sr2h2qcfw2PreI LS recs i ++ (LS i).flatMap recs := by
  unfold sr2h2qcfw2PreI
  rw [sr2h2qcfw2Fl_succ, List.flatMap_append]

theorem sr2h2qcfw2PreI_prefix (LS : ℕ → List ℕ) (recs : ℕ → List X) {i R : ℕ} (h : i ≤ R) :
    ∃ t, sr2h2qcfw2PreI LS recs R = sr2h2qcfw2PreI LS recs i ++ t := by
  obtain ⟨t, ht⟩ := sr2h2qcfw2Fl_prefix LS h
  exact ⟨t.flatMap recs, by unfold sr2h2qcfw2PreI; rw [ht, List.flatMap_append]⟩

/-- The slice of row `i` in the full list. -/
theorem sr2h2qcfw2PreI_slice (LS : ℕ → List ℕ) (recs : ℕ → List X) {i R : ℕ} (h : i < R)
    (u : ℕ) (hu : u < ((LS i).flatMap recs).length) :
    ∃ hv : (sr2h2qcfw2PreI LS recs i).length + u < (sr2h2qcfw2PreI LS recs R).length,
      (sr2h2qcfw2PreI LS recs R)[(sr2h2qcfw2PreI LS recs i).length + u] =
        ((LS i).flatMap recs)[u] := by
  obtain ⟨t, ht⟩ := sr2h2qcfw2PreI_prefix LS recs (Nat.succ_le_of_lt h)
  rw [sr2h2qcfw2PreI_succ] at ht
  have hl : (sr2h2qcfw2PreI LS recs i).length + u < (sr2h2qcfw2PreI LS recs R).length := by
    rw [ht]; simp at hu ⊢; omega
  refine ⟨hl, ?_⟩
  simp only [ht, List.append_assoc]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hu]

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
# Hub planner core, stage F RAM, part W: the incidence multiset (`ModSr2Hub2PlanQCoreFRamWMath2`)

Prefix `sr2h2qcfw2`. For a row with layers `ls` (as 4-tuples of naturals) the records produced by the layer procedure
(`sr2h2qcfw2Recs`) form the multiset `sr2h2rIncM` of the spec.
-/

namespace APSPResearch.Modular.SharedRows


theorem sr2h2qcfw2_sum_ite_range {X : Type*} (J : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → X) :
    ∑ i ∈ Finset.range J, (if P i then ({g i} : Multiset X) else 0) =
      (((List.range J).filter (fun i => decide (P i))).map g : List X) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append, List.map_append]
    by_cases h : P J
    · simp [h]; rfl
    · simp [h]

theorem sr2h2qcfw2_filterMap_mem {X : Type*} (cols : List ℕ) (mk : ℕ → X) (run : List ℕ) :
    (run.filterMap fun j => if j ∈ cols then some (mk (cols.idxOf j)) else none) =
      ((run.filter fun j => decide (j ∈ cols)).map fun j => mk (cols.idxOf j)) := by
  induction run with
  | nil => simp
  | cons y t ih =>
    by_cases hy : y ∈ cols <;> simp [List.filterMap_cons, List.filter_cons, hy, ih]

/-- One layer: the records along the run equal the records over the columns, as multisets. -/
theorem sr2h2qcfw2_inc_layer {X : Type*} (cols : List ℕ) (hnd : cols.Nodup) (n : ℕ)
    (hlt : ∀ j ∈ cols, j < n) (en : ℕ → Bool) (mk : ℕ → X) (run : List ℕ) (hrn : run.Nodup)
    (hrm : ∀ j, j ∈ run ↔ (j < n ∧ en j = true)) :
    (((run.filterMap fun j => if j ∈ cols then some (mk (cols.idxOf j)) else none) : List X) :
        Multiset X) =
      ∑ j' ∈ Finset.range cols.length, (if en (cols.getD j' 0) = true then ({mk j'} : Multiset X) else 0) := by
  rw [sr2h2qcfw2_sum_ite_range cols.length (fun j' => en (cols.getD j' 0) = true) mk]
  have h1 : List.Perm run ((List.range n).filter en) := by
    refine (List.perm_ext_iff_of_nodup hrn ((List.nodup_range).filter _)).2 fun j => ?_
    rw [hrm j]; simp
  have h2 := sr2h2qcfw2_perm_core cols hnd n hlt en mk
  rw [sr2h2qcfw2_filterMap_mem]
  have h4 : List.Perm ((run.filter fun j => decide (j ∈ cols)).map fun j => mk (cols.idxOf j))
      (((List.range n).filter (fun j => en j && decide (j ∈ cols))).map
        (fun j => mk (cols.idxOf j))) := by
    refine List.Perm.map _ ?_
    have := h1.filter (fun j => decide (j ∈ cols))
    rw [List.filter_filter] at this
    simpa [Bool.and_comm] using this
  exact Multiset.coe_eq_coe.2 (h4.trans (by simpa using h2.symm))

/-- **The incidences, per layer along the run = per column.** -/
theorem sr2h2qcfw2_inc_generic {X Y : Type*} (cols : List ℕ) (hnd : cols.Nodup) (n : ℕ)
    (hlt : ∀ j ∈ cols, j < n) (en : Y → ℕ → Bool) (mk : Y → ℕ → X) (run : Y → List ℕ)
    (layers : List Y)
    (hrun : ∀ x ∈ layers, (run x).Nodup ∧ ∀ j, j ∈ run x ↔ (j < n ∧ en x j = true)) :
    ((layers.flatMap (fun x => (run x).filterMap (fun j =>
        if j ∈ cols then some (mk x (cols.idxOf j)) else none)) : List X) : Multiset X) =
      ∑ j' ∈ Finset.range cols.length,
        (((layers.filter (fun x => en x (cols.getD j' 0))).map (fun x => mk x j') : List X) :
          Multiset X) := by
  induction layers with
  | nil => simp
  | cons x t ih =>
    have ht := ih fun y hy => hrun y (List.mem_cons_of_mem _ hy)
    obtain ⟨hn, hm⟩ := hrun x List.mem_cons_self
    rw [List.flatMap_cons, ← Multiset.coe_add, ht,
      sr2h2qcfw2_inc_layer cols hnd n hlt (en x) (mk x) (run x) hn hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases h : en x (cols.getD j' 0) = true
    · simp only [List.filter_cons, h, if_true, List.map_cons, ← Multiset.cons_coe]
      rw [Multiset.singleton_add]
    · have h' : en x (cols.getD j' 0) = false := by simpa using h
      simp only [List.filter_cons, h', Bool.false_eq_true, ite_false, zero_add]


theorem sr2h2qcfw2_recs_eq_filterMap (cs : List ℕ) (D1 sh pool : ℕ) (run : List ℕ) :
    sr2h2qcfw2Recs (fun j => if j ∈ cs then cs.idxOf j + 1 else 0) D1 sh pool run =
      run.filterMap (fun j => if j ∈ cs then some (cs.idxOf j, D1, sh, pool) else none) := by
  unfold sr2h2qcfw2Recs
  refine List.filterMap_congr fun j _ => ?_
  by_cases h : j ∈ cs <;> simp [h]

theorem sr2h2qcfw2_incM_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) (r' : Fin (G.pcs pc).rows.length)
    (hnd : ((G.pcs pc).cols.map Fin.val).Nodup)
    (shF poolF : G.Lay → ℕ) (run : G.Lay → List ℕ)
    (hsh : ∀ x ∈ G.pcLay pc r', (G.pcSh pc x).val = shF x)
    (hpool : ∀ x ∈ G.pcLay pc r', (G.base.orig x.1.2).val = poolF x)
    (hrun : ∀ x ∈ G.pcLay pc r', (run x).Nodup ∧ ∀ j, j ∈ run x ↔
      ∃ jf : Fin E.x.n, jf.val = j ∧ decide (G.base.sub jf = x.2.2) = true ∧
        decide ((rootInstOfListInst E.x E.w).L x.2.1 jf).Nonempty = true) :
    (((G.pcLay pc r').flatMap (fun x => sr2h2qcfw2Recs
        (fun j => if j ∈ (G.pcs pc).cols.map Fin.val then
          ((G.pcs pc).cols.map Fin.val).idxOf j + 1 else 0)
        x.2.1.val (shF x) (poolF x) (run x)) : List (ℕ × ℕ × ℕ × ℕ)) :
      Multiset (ℕ × ℕ × ℕ × ℕ)) = G.sr2h2rIncM pc r' := by
  classical
  set cs := (G.pcs pc).cols.map Fin.val with hcs
  have hlt : ∀ j ∈ cs, j < E.x.n := by
    intro j hj
    obtain ⟨jf, -, rfl⟩ := List.mem_map.1 hj
    exact jf.isLt
  set J := (G.pcs pc).cols.length with hJ
  have hcsl : cs.length = J := by simp [hcs, hJ]
  let en : G.Lay → ℕ → Bool := fun x j =>
    if h : j < E.x.n then
      (decide (G.base.sub ⟨j, h⟩ = x.2.2) &&
        decide ((rootInstOfListInst E.x E.w).L x.2.1 ⟨j, h⟩).Nonempty)
    else false
  let mk : G.Lay → ℕ → ℕ × ℕ × ℕ × ℕ := fun x j' => (j', x.2.1.val, shF x, poolF x)
  have hrn : ∀ x ∈ G.pcLay pc r', (run x).Nodup ∧ ∀ j, j ∈ run x ↔ (j < E.x.n ∧ en x j = true) := by
    intro x hx
    refine ⟨(hrun x hx).1, fun j => ?_⟩
    rw [(hrun x hx).2 j]
    constructor
    · rintro ⟨jf, rfl, h1, h2⟩
      refine ⟨jf.isLt, ?_⟩
      simp [en, h1, h2]
    · rintro ⟨hj, hen⟩
      refine ⟨⟨j, hj⟩, rfl, ?_⟩
      simp only [en, dif_pos hj, Bool.and_eq_true] at hen
      exact hen
  have hrw : (fun x : G.Lay => sr2h2qcfw2Recs
        (fun j => if j ∈ cs then cs.idxOf j + 1 else 0)
        x.2.1.val (shF x) (poolF x) (run x)) =
      fun x => (run x).filterMap (fun j => if j ∈ cs then some (mk x (cs.idxOf j)) else none) := by
    funext x
    exact sr2h2qcfw2_recs_eq_filterMap cs x.2.1.val (shF x) (poolF x) (run x)
  rw [hrw]
  have hgen := sr2h2qcfw2_inc_generic cs hnd E.x.n hlt en mk run (G.pcLay pc r') hrn
  rw [hgen, hcsl]
  unfold Sr2hp2Geo.sr2h2rIncM
  rw [Sr2hp2Geo.sr2h2r_univ_bind]
  let F : ℕ → Multiset (ℕ × ℕ × ℕ × ℕ) := fun j'' =>
    ((((G.pcLay pc r').filter (fun x => en x (cs.getD j'' 0))).map (fun x => mk x j'') :
      List (ℕ × ℕ × ℕ × ℕ)) : Multiset (ℕ × ℕ × ℕ × ℕ))
  rw [← Fin.sum_univ_eq_sum_range F J]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Multiset.map_coe]
  dsimp only [F]
  refine congrArg _ ?_
  have hcj : cs.getD j'.val 0 = (G.pcJ pc j').val := by
    have hl : j'.val < (G.pcs pc).cols.length := j'.isLt
    simp [hcs, Sr2hp2Geo.pcJ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  unfold Sr2hp2Geo.pcAct
  rw [List.filter_filter]
  have hf : ∀ x : G.Lay, en x (cs.getD j'.val 0) =
      (decide ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).Nonempty &&
        decide (G.base.sub (G.pcJ pc j') = x.2.2)) := by
    intro x
    rw [hcj]
    simp only [en, dif_pos (G.pcJ pc j').isLt]
    exact Bool.and_comm _ _
  have hfil : (G.pcLay pc r').filter (fun x => en x (cs.getD j'.val 0)) =
      (G.pcLay pc r').filter (fun x =>
        decide ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).Nonempty &&
        decide (G.base.sub (G.pcJ pc j') = x.2.2)) :=
    List.filter_congr (fun x _ => hf x)
  rw [hfil]
  refine List.map_congr_left fun x hx => ?_
  have hxl : x ∈ G.pcLay pc r' := (List.mem_filter.1 hx).1
  simp only [mk, hsh x hxl, hpool x hxl]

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
# Hub planner core, stage F RAM, part W: the table words are a piece table (`ModSr2Hub2PlanQCoreFRamWTab`)

Prefix `sr2h2qcfw2`.
`sr2h2qcfw2_tabAt` shows that the words written by part W (`TabW`) are an `Sr2h2rTabAt` of the piece.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The link of a piece with the geometry.** `decode` reads a layer index of `RD` as a layer of the geometry. -/
structure Sr2h2qcfw2Link {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) (K : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData) where
  hn : K.e.n = E.x.n
  hR : d.R = (G.pcs pc).rows.length
  hcs : d.cs = (G.pcs pc).cols.map Fin.val
  hnd : ((G.pcs pc).cols.map Fin.val).Nodup
  hIlen : d.slab.length = (G.pcs pc).slab.length
  hI : ∀ i (h1 : i < d.slab.length) (h2 : i < (G.pcs pc).slab.length),
    d.slab[i] = ((G.pcs pc).slab[i]).val
  hrowv : ∀ r' : Fin (G.pcs pc).rows.length, d.rowv r'.val = (G.pcV pc r').val
  htail : (d.tail : ℤ) = if (G.pcs pc).tail then 1 else 0
  hN : d.N = (G.pcs pc).N
  hf : d.f = ((G.pcs pc).f.val : ℕ)
  he : d.ev = (G.pcs pc).e
  hwRed : d.wRed = (G.pcs pc).wRed
  hs : d.s = (G.pcs pc).s
  decode : ℕ → G.Lay
  shF : G.Lay → ℕ
  poolF : G.Lay → ℕ
  run : G.Lay → List ℕ
  hLS : ∀ i (hi : i < (G.pcs pc).rows.length),
    ((d.LS i).map decode).Perm (G.pcLay pc ⟨i, hi⟩)
  hsh : ∀ r', ∀ x ∈ G.pcLay pc r', (G.pcSh pc x).val = shF x
  hpool : ∀ r', ∀ x ∈ G.pcLay pc r', (G.base.orig x.1.2).val = poolF x
  hrun : ∀ r', ∀ x ∈ G.pcLay pc r', (run x).Nodup ∧ ∀ j, j ∈ run x ↔
    ∃ jf : Fin E.x.n, jf.val = j ∧ decide (G.base.sub jf = x.2.2) = true ∧
      decide ((rootInstOfListInst E.x E.w).L x.2.1 jf).Nonempty = true
  hd3 : ∀ i < d.R, ∀ idx ∈ d.LS i, K.e.rd idx 3 = (decode idx).2.1.val
  hshI : ∀ i < d.R, ∀ idx ∈ d.LS i, K.e.sh idx = shF (decode idx)
  hpoolI : ∀ i < d.R, ∀ idx ∈ d.LS i, K.e.orig (K.e.rd idx 2) = poolF (decode idx)
  hrunI : ∀ i < d.R, ∀ idx ∈ d.LS i, K.e.run idx = run (decode idx)

namespace Sr2h2qcfw2Link

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
  {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {d : Sr2h2qcfw2PcData}

theorem hlt (L : Sr2h2qcfw2Link G pc K d) : ∀ j ∈ d.cs, j < K.e.n := by
  intro j hj
  rw [L.hcs] at hj
  obtain ⟨jf, -, rfl⟩ := List.mem_map.1 hj
  rw [L.hn]; exact jf.isLt

/-- The records of row `i`, as a multiset, are the incidences of the row. -/
theorem rowRecs (L : Sr2h2qcfw2Link G pc K d) (r' : Fin (G.pcs pc).rows.length) :
    ((((d.LS r'.val).flatMap (K.ek d).recs : List (ℕ × ℕ × ℕ × ℕ))) :
      Multiset (ℕ × ℕ × ℕ × ℕ)) = G.sr2h2rIncM pc r' := by
  have hji : (K.ek d).jinv = sr2h2qcfw2JinvF d.cs := K.e.withJ_jinv d.cs (L.hcs ▸ L.hnd) L.hlt
  have hR : r'.val < d.R := by have := r'.isLt; rw [L.hR]; exact this
  have step : (d.LS r'.val).flatMap (K.ek d).recs =
      ((d.LS r'.val).map L.decode).flatMap (fun x => sr2h2qcfw2Recs
        (fun j => if j ∈ (G.pcs pc).cols.map Fin.val then
          ((G.pcs pc).cols.map Fin.val).idxOf j + 1 else 0)
        x.2.1.val (L.shF x) (L.poolF x) (L.run x)) := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun idx hidx => ?_
    show sr2h2qcfw2Recs (K.ek d).jinv (K.e.rd idx 3) (K.e.sh idx) (K.e.orig (K.e.rd idx 2))
      (K.e.run idx) = _
    rw [hji, L.hd3 _ hR idx hidx, L.hshI _ hR idx hidx, L.hpoolI _ hR idx hidx,
      L.hrunI _ hR idx hidx, L.hcs]
    rfl
  rw [step, Multiset.coe_eq_coe.2 ((L.hLS r'.val r'.isLt).flatMap_right _)]
  exact sr2h2qcfw2_incM_eq G pc r' L.hnd L.shF L.poolF L.run (L.hsh r') (L.hpool r') (L.hrun r')

end Sr2h2qcfw2Link

/-- The addresses of the table of a piece written at `F`. -/
def Sr2h2qcfw2Glob.ta {lim : Limits} (K : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData) (F : ℕ) :
    Sr2h2rTabAd :=
  ⟨F + 17, F + 17 + d.R, F + 17 + d.R + (d.R + 1), F + 17 + d.R + (d.R + 1) + K.nInc d,
    F + 17 + d.R + (d.R + 1) + 2 * K.nInc d, F + 17 + d.R + (d.R + 1) + 3 * K.nInc d,
    F + 17 + d.R + (d.R + 1) + 4 * K.nInc d,
    F + 17 + d.R + (d.R + 1) + 4 * K.nInc d + d.J, K.offs d⟩

set_option maxHeartbeats 8000000 in
/-- **The words of part W are a piece table.** -/
theorem sr2h2qcfw2_tabAt {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {d : Sr2h2qcfw2PcData} {F : ℕ} {μ : ℕ → ℤ}
    (L : Sr2h2qcfw2Link G pc K d) (hT : K.TabW d F μ) :
    Sr2h2rTabAt G pc μ F (K.ta d F) := by
  obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩,
    hrv, hof, hA, hc, hs⟩ := hT
  have hJl : d.J = (G.pcs pc).cols.length := by
    show d.cs.length = _
    rw [L.hcs]; simp
  have hAl : (K.A d).length = K.nInc d := rfl
  have hoffS : ∀ r', K.offs d (r' + 1) = K.offs d r' + ((d.LS r').flatMap (K.ek d).recs).length :=
    fun r' => by
      show (sr2h2qcfw2PreI d.LS (K.ek d).recs (r' + 1)).length = _
      rw [sr2h2qcfw2PreI_succ, List.length_append]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, L.hR]
  · rw [h1, hJl]
  · rw [h2, L.hIlen]
  · rw [h3, L.htail]
  · rw [h4, L.hN]
  · rw [h5, L.hf]
  · rw [h6, L.he]
  · rw [h7, L.hwRed]
  · rw [h8, L.hs]
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · intro r'
    have hr : r'.val < d.R := by have := r'.isLt; rw [L.hR]; exact this
    show μ (F + 17 + r'.val) = _
    rw [hrv r'.val hr, L.hrowv r']
  · intro j'
    have hj : j'.val < d.J := by have := j'.isLt; rw [hJl]; exact this
    show μ (F + 17 + d.R + (d.R + 1) + 4 * K.nInc d + j'.val) = _
    rw [hc j'.val hj]
    rw [L.hcs]
    simp [Sr2hp2Geo.pcJ, List.getD_eq_getElem?_getD]
  · intro i'
    have hi : i'.val < d.slab.length := by have := i'.isLt; rw [L.hIlen]; exact this
    show μ (F + 17 + d.R + (d.R + 1) + 4 * K.nInc d + d.J + i'.val) = _
    rw [hs i'.val hi, L.hI i'.val hi i'.isLt]
    rfl
  · intro r' hr'
    have : r' ≤ d.R := by rw [L.hR]; exact hr'
    show μ (F + 17 + d.R + r') = _
    exact hof r' this
  · show K.offs d 0 = 0
    simp [Sr2h2qcfw2Glob.offs, sr2h2qcfw2Offs, sr2h2qcfw2Fl]
  · intro r' hr'
    show K.offs d r' ≤ K.offs d (r' + 1)
    rw [hoffS r']
    omega
  · intro r'
    have hr : r'.val < d.R := by have := r'.isLt; rw [L.hR]; exact this
    rw [← L.rowRecs r']
    refine congrArg (fun l : List (ℕ × ℕ × ℕ × ℕ) => (l : Multiset (ℕ × ℕ × ℕ × ℕ))) ?_
    have hlen : K.offs d (r'.val + 1) - K.offs d r'.val = ((d.LS r'.val).flatMap (K.ek d).recs).length := by
      rw [hoffS r'.val]; omega
    show List.map _ (List.range (K.offs d (r'.val + 1) - K.offs d r'.val)) = _
    rw [hlen]
    refine List.ext_getElem (by simp) fun u hu hu' => ?_
    simp only [List.getElem_map, List.getElem_range]
    obtain ⟨hv, hval⟩ := sr2h2qcfw2PreI_slice d.LS (K.ek d).recs hr u hu'
    have hvA : K.offs d r'.val + u < (K.A d).length := hv
    obtain ⟨a1, a2, a3, a4⟩ := hA (K.offs d r'.val + u) hvA
    have e1 : (F + 17 + d.R + (d.R + 1) + K.offs d r'.val + u) =
      F + 17 + d.R + (d.R + 1) + (K.offs d r'.val + u) := by ring
    have hAeq : (K.A d)[K.offs d r'.val + u] = ((d.LS r'.val).flatMap (K.ek d).recs)[u] := hval
    show (((μ (F + 17 + d.R + (d.R + 1) + K.offs d r'.val + u)).toNat,
      (μ (F + 17 + d.R + (d.R + 1) + K.nInc d + K.offs d r'.val + u)).toNat,
      (μ (F + 17 + d.R + (d.R + 1) + 2 * K.nInc d + K.offs d r'.val + u)).toNat,
      (μ (F + 17 + d.R + (d.R + 1) + 3 * K.nInc d + K.offs d r'.val + u)).toNat) : ℕ × ℕ × ℕ × ℕ) = _
    rw [show F + 17 + d.R + (d.R + 1) + K.nInc d + K.offs d r'.val + u =
      F + 17 + d.R + (d.R + 1) + K.nInc d + (K.offs d r'.val + u) by ring,
      show F + 17 + d.R + (d.R + 1) + 2 * K.nInc d + K.offs d r'.val + u =
      F + 17 + d.R + (d.R + 1) + 2 * K.nInc d + (K.offs d r'.val + u) by ring,
      show F + 17 + d.R + (d.R + 1) + 3 * K.nInc d + K.offs d r'.val + u =
      F + 17 + d.R + (d.R + 1) + 3 * K.nInc d + (K.offs d r'.val + u) by ring, e1, a1, a2, a3, a4,
      ← hAeq]
    simp
  · intro t ht
    have ht' : t < (K.A d).length := by
      have : K.offs d (G.pcs pc).rows.length = (K.A d).length := by rw [← L.hR]; rfl
      have ht2 : t < K.offs d (G.pcs pc).rows.length := ht
      omega
    obtain ⟨a1, a2, a3, a4⟩ := hA t ht'
    show 0 ≤ μ (F + 17 + d.R + (d.R + 1) + t) ∧ 0 ≤ μ (F + 17 + d.R + (d.R + 1) + K.nInc d + t) ∧
      0 ≤ μ (F + 17 + d.R + (d.R + 1) + 2 * K.nInc d + t) ∧
      0 ≤ μ (F + 17 + d.R + (d.R + 1) + 3 * K.nInc d + t)
    rw [a1, a2, a3, a4]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- The table data of region F built from the pieces `dd`. -/
def Sr2h2qcfw2Glob.tabD {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData) (hK : K.nPc = G.nPc) : Sr2h2qcTabD G where
  PTS := K.RE + 4
  FREE0 := K.Fk dd K.nPc
  PEND := K.Fk dd K.nPc + K.Res dd K.nPc
  PT := fun k => K.Fk dd k.val
  ta := fun k => K.ta (dd k.val) (K.Fk dd k.val)

set_option maxHeartbeats 8000000 in
/-- **Region F facts from the body.** -/
theorem sr2h2qcfw2_tabs {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {K : Sr2h2qcfw2Glob lim} {dd : ℕ → Sr2h2qcfw2PcData} (hK : K.nPc = G.nPc)
    (L : ∀ k : Fin G.nPc, Sr2h2qcfw2Link G k K (dd k.val)) {μ' : ℕ → ℤ} {R : ℕ}
    (h0 : μ' K.RE = K.nPc) (h1 : μ' (K.RE + 1) = ((K.RE + 4 : ℕ) : ℤ))
    (h2 : μ' (K.RE + 2) = ((K.Fk dd K.nPc : ℕ) : ℤ))
    (h3 : μ' (K.RE + 3) = ((K.Fk dd K.nPc + K.Res dd K.nPc : ℕ) : ℤ))
    (hpt : ∀ k < K.nPc, μ' (K.RE + 4 + k) = ((K.Fk dd k : ℕ) : ℤ))
    (htab : ∀ k < K.nPc, K.TabW (dd k) (K.Fk dd k) μ')
    (hR : K.Fk dd K.nPc + K.Res dd K.nPc ≤ R) :
    Sr2h2qcfTabsAt G (K.tabD dd hK) K.RE R μ' := by
  have hFg := K.Fk_ge dd K.nPc
  refine ⟨by rw [h0, hK], h1, h2, h3, le_refl _, by simp [Sr2h2qcfw2Glob.tabD]; omega, ?_, ?_, ?_, ?_⟩
  · intro k
    have := hpt k.val (by rw [hK]; exact k.isLt)
    simpa [Sr2h2qcfw2Glob.tabD, add_assoc] using this
  · intro μ'' hag k
    have hk : k.val < K.nPc := by rw [hK]; exact k.isLt
    have hsucc := K.Fk_succ dd k.val
    have hmono := K.Fk_mono dd (i := k.val + 1) (j := K.nPc) hk
    have hge := K.Fk_ge dd k.val
    have hF0 : (K.tabD dd hK).FREE0 = K.Fk dd K.nPc := rfl
    have hT := K.TabW_transfer (dd k.val) (htab k.val hk) (μ' := μ'') (fun x hx1 hx2 => hag x (by omega) (by omega))
    exact sr2h2qcfw2_tabAt (L k) hT
  · intro k
    have hk : k.val < K.nPc := by rw [hK]; exact k.isLt
    have hsucc := K.Fk_succ dd k.val
    have hmono := K.Fk_mono dd (i := k.val + 1) (j := K.nPc) hk
    have hge := K.Fk_ge dd k.val
    have hLk := L k
    have hJl : (dd k.val).J = (G.pcs k).cols.length := by
      show (dd k.val).cs.length = _
      rw [hLk.hcs]; simp
    have hRl := hLk.hR
    have hIl := hLk.hIlen
    have hszd : K.sz (dd k.val) = 17 + (dd k.val).R + ((dd k.val).R + 1) + 4 * K.nInc (dd k.val) +
      (dd k.val).J + (dd k.val).slab.length := rfl
    have hoR : (K.ta (dd k.val) (K.Fk dd k.val)).incOff (G.pcs k).rows.length = K.nInc (dd k.val) := by
      show K.offs (dd k.val) (G.pcs k).rows.length = _
      rw [← hRl]; rfl
    have hoR2 : K.offs (dd k.val) (G.pcs k).rows.length = K.nInc (dd k.val) := by
      rw [← hRl]; rfl
    show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    simp only [Sr2h2qcfw2Glob.tabD, Sr2h2qcfw2Glob.ta]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · have hsum : ∑ k : Fin G.nPc, sr2h2qSz G k ((K.tabD dd hK).ta k) = K.Res dd K.nPc := by
      have hres : K.Res dd K.nPc = ∑ j ∈ Finset.range G.nPc, sr2h2rPcSz (K.nInc (dd j)) (dd j).R
          (dd j).J (dd j).slab.length K.e.n := by
        unfold Sr2h2qcfw2Glob.Res; rw [hK]
      rw [hres, ← Fin.sum_univ_eq_sum_range (fun j => sr2h2rPcSz (K.nInc (dd j)) (dd j).R
        (dd j).J (dd j).slab.length K.e.n) G.nPc]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hLk := L k
      have hJl : (dd k.val).J = (G.pcs k).cols.length := by
        show (dd k.val).cs.length = _
        rw [hLk.hcs]; simp
      have hoR2 : K.offs (dd k.val) (G.pcs k).rows.length = K.nInc (dd k.val) := by
        rw [← hLk.hR]; rfl
      show sr2h2rPcSz (K.offs (dd k.val) (G.pcs k).rows.length) (G.pcs k).rows.length
        (G.pcs k).cols.length (G.pcs k).slab.length E.x.n = _
      rw [hoR2, ← hLk.hR, ← hJl, ← hLk.hIlen, ← hLk.hn]
    refine ⟨?_, hR⟩
    show K.Fk dd K.nPc + ∑ k : Fin G.nPc, sr2h2qSz G k ((K.tabD dd hK).ta k) ≤ K.Fk dd K.nPc + K.Res dd K.nPc
    rw [hsum]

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
# Part W (binary-search variant): counting lemmas (`ModSr2Hub2PlanQCoreFRamWBsZCnt`)

Prefix `sr2h2qcfwbs`. For a sorted run, the scanned count `Lbw (jh+1) - Lbw jl` is at most the number of run entries that are chunk columns, as soon as
every run entry in `[jl, jh]` is a chunk column. The number of records of a run is the number of run entries with positive `jinv`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfwbsLbw_cnt {l : List ℕ} {jl jh : ℕ} {Q : ℕ → Prop} [DecidablePred Q]
    (hl : ∀ a ∈ l, jl ≤ a) (hQ : ∀ a ∈ l, a ≤ jh → Q a) :
    sr2h2qcfwbsLbw l (jh + 1) ≤ l.countP (fun a => decide (Q a)) := by
  induction l with
  | nil => simp [sr2h2qcfwbsLbw]
  | cons a l ih =>
    unfold sr2h2qcfwbsLbw
    split_ifs with h
    · have ih' := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
        (fun b hb => hQ b (List.mem_cons_of_mem _ hb))
      have := hQ a (List.mem_cons_self) (by omega)
      rw [List.countP_cons_of_pos (by simpa using this)]
      omega
    · omega

theorem sr2h2qcfwbsScn_le {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) {jl jh : ℕ} (hj : jl ≤ jh + 1)
    {Q : ℕ → Prop} [DecidablePred Q] (hQ : ∀ a ∈ l, jl ≤ a → a ≤ jh → Q a) :
    sr2h2qcfwbsLbw l (jh + 1) - sr2h2qcfwbsLbw l jl ≤ l.countP (fun a => decide (Q a)) := by
  induction l with
  | nil => simp [sr2h2qcfwbsLbw]
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have ih' := ih hs.2 (fun b hb => hQ b (List.mem_cons_of_mem _ hb))
    have hc : l.countP (fun a => decide (Q a)) ≤ (a :: l).countP (fun a => decide (Q a)) :=
      by rw [List.countP_cons]; omega
    by_cases h1 : a < jl
    · have e1 : sr2h2qcfwbsLbw (a :: l) jl = sr2h2qcfwbsLbw l jl + 1 := by
        simp [sr2h2qcfwbsLbw, h1]
      have e2 : sr2h2qcfwbsLbw (a :: l) (jh + 1) = sr2h2qcfwbsLbw l (jh + 1) + 1 := by
        simp [sr2h2qcfwbsLbw]; omega
      omega
    · have e1 : sr2h2qcfwbsLbw (a :: l) jl = 0 := by simp [sr2h2qcfwbsLbw, h1]
      rw [e1]
      by_cases h2 : a < jh + 1
      · have e2 : sr2h2qcfwbsLbw (a :: l) (jh + 1) = sr2h2qcfwbsLbw l (jh + 1) + 1 := by
          simp [sr2h2qcfwbsLbw, h2]
        have hQa := hQ a (List.mem_cons_self) (by omega) (by omega)
        have h3 := sr2h2qcfwbsLbw_cnt (l := l) (jl := jl) (jh := jh) (Q := Q)
          (fun b hb => le_trans (by omega) (hs.1 b hb))
          (fun b hb hb2 => hQ b (List.mem_cons_of_mem _ hb) (le_trans (by omega) (hs.1 b hb)) hb2)
        rw [e2, List.countP_cons_of_pos (by simpa using hQa)]
        omega
      · have e2 : sr2h2qcfwbsLbw (a :: l) (jh + 1) = 0 := by simp [sr2h2qcfwbsLbw, h2]
        omega

/-- The records of a run. -/
theorem sr2h2qcfwbsRecs_len (jinv : ℕ → ℕ) (D1 sh pool : ℕ) (run : List ℕ) :
    (sr2h2qcfw2Recs jinv D1 sh pool run).length = run.countP (fun j => decide (0 < jinv j)) := by
  unfold sr2h2qcfw2Recs
  induction run with
  | nil => simp
  | cons a l ih =>
    simp only [List.filterMap_cons]
    by_cases h : 0 < jinv a
    · simp [h, ih, List.countP_cons_of_pos]
    · simp [h, ih]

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
# Part W (binary-search variant): the rows time in terms of counts (`ModSr2Hub2PlanQCoreFRamWBsZRows`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsLT LS R` = number of layers of the first `R` rows, `sr2h2qcfwbsSC e jl jh LS R` = total scanned count.
`sr2h2qcfwbsRowsT_le`: `RowsT ≤ 810·SC + (2·LBT n + 2270)·LT + 328·R + 200` when every cell run has length at most `n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The number of layers of the first `R` rows. -/
def sr2h2qcfwbsLT (LS : ℕ → List ℕ) (R : ℕ) : ℕ := ∑ r ∈ Finset.range R, (LS r).length

/-- The total scanned count. -/
def sr2h2qcfwbsSC {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (LS : ℕ → List ℕ) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ m ∈ Finset.range (LS r).length, e.scn jl jh ((LS r).getD m 0)

theorem sr2h2qcfwbsLBT_mono {a b : ℕ} (h : a ≤ b) : sr2h2qcfwbsLBT a ≤ sr2h2qcfwbsLBT b := by
  unfold sr2h2qcfwbsLBT
  have := Nat.size_le_size h
  nlinarith [Nat.zero_le (Nat.size a), Nat.zero_le (Nat.size b)]

theorem sr2h2qcfwbsRowsT_le {lim : Limits} (e : Sr2h2qcfw2Env lim) (jl jh : ℕ) (LS : ℕ → List ℕ)
    (R n : ℕ)
    (hlen : ∀ r < R, ∀ m < (LS r).length,
      e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0)) ≤ n) :
    sr2h2qcfwbsRowsT e jl jh LS R ≤ 810 * sr2h2qcfwbsSC e jl jh LS R +
      (2 * sr2h2qcfwbsLBT n + 2270) * sr2h2qcfwbsLT LS R + 328 * R + 200 := by
  unfold sr2h2qcfwbsRowsT sr2h2qcfwbsSC sr2h2qcfwbsLT
  have hrow : ∀ r ∈ Finset.range R, sr2h2qcfwbsRowT e jl jh LS r + 8 ≤
      810 * ∑ m ∈ Finset.range (LS r).length, e.scn jl jh ((LS r).getD m 0) +
        (2 * sr2h2qcfwbsLBT n + 2270) * (LS r).length + 328 := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    unfold sr2h2qcfwbsRowT sr2h2qcfwbsInnerT
    have h1 : ∀ m ∈ Finset.range (LS r).length,
        sr2h2qcfwbsLayT (e.co (e.key ((LS r).getD m 0) + 1) - e.co (e.key ((LS r).getD m 0)))
          (e.scn jl jh ((LS r).getD m 0)) + 70 ≤
        810 * e.scn jl jh ((LS r).getD m 0) + (2 * sr2h2qcfwbsLBT n + 2270) := by
      intro m hm
      have := sr2h2qcfwbsLBT_mono (hlen r hr' m (Finset.mem_range.1 hm))
      unfold sr2h2qcfwbsLayT
      omega
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib (f := fun m => 810 * e.scn jl jh ((LS r).getD m 0)),
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    simp only []
    nlinarith [h2]
  have h3 := Finset.sum_le_sum hrow
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at h3
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  nlinarith [h3]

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
# Part W (binary-search variant): scanned counts and layers are bounded by the incidences (`ModSr2Hub2PlanQCoreFRamWBsZRec`)

Prefix `sr2h2qcfwbs`. `Sr2h2qcfwbsChunkOK G pc`: every layer of the piece has an enabled name among the piece's columns (activity), the enabled names of a layer
between the first and the last column of the piece are columns (contiguity), and the column names are strictly increasing. For a piece linked to the
geometry (`Sr2h2qcfw2Link`) this gives: every layer has a record, the scanned count of a layer is at most its record count
(`sr2h2qcfwbsZ_lt_le`, `sr2h2qcfwbsZ_sc_le`), and the incidence count is at most `pcNPre` (`sr2h2qcfwbsZ_ninc_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Enabled name `j` at the donor point of the layer `x`. -/
def Sr2h2qcfwbsEn {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (x : G.Lay)
    (j : Fin E.x.n) : Prop :=
  G.base.sub j = x.2.2 ∧ ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty

structure Sr2h2qcfwbsChunkOK {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) : Prop where
  hact : ∀ r' x, x ∈ G.pcLay pc r' → ∃ j ∈ (G.pcs pc).cols, Sr2h2qcfwbsEn G x j
  hcont : ∀ r' x, x ∈ G.pcLay pc r' → ∀ j, Sr2h2qcfwbsEn G x j → (G.pcs pc).cols ≠ [] →
    ((G.pcs pc).cols.map Fin.val).getD 0 0 ≤ j.val →
    j.val ≤ ((G.pcs pc).cols.map Fin.val).getD ((G.pcs pc).cols.length - 1) 0 →
    j ∈ (G.pcs pc).cols
  hsort : ((G.pcs pc).cols.map Fin.val).Pairwise (· < ·)

namespace Sr2h2qcfw2Link

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
  {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {d : Sr2h2qcfw2PcData}

theorem decode_mem (L : Sr2h2qcfw2Link G pc K d) {r : ℕ} (hr : r < d.R) {idx : ℕ}
    (hidx : idx ∈ d.LS r) :
    L.decode idx ∈ G.pcLay pc ⟨r, by rw [← L.hR]; exact hr⟩ :=
  ((L.hLS r (by rw [← L.hR]; exact hr)).mem_iff).1 (List.mem_map.2 ⟨idx, hidx, rfl⟩)

theorem run_mem (L : Sr2h2qcfw2Link G pc K d) {r : ℕ} (hr : r < d.R) {idx : ℕ}
    (hidx : idx ∈ d.LS r) (j : ℕ) :
    j ∈ K.e.run idx ↔ ∃ jf : Fin E.x.n, jf.val = j ∧ Sr2h2qcfwbsEn G (L.decode idx) jf := by
  rw [L.hrunI r hr idx hidx]
  have := (L.hrun ⟨r, by rw [← L.hR]; exact hr⟩ _ (L.decode_mem hr hidx)).2 j
  rw [this]
  simp only [Sr2h2qcfwbsEn, decide_eq_true_eq]

theorem recs_len (L : Sr2h2qcfw2Link G pc K d) (idx : ℕ) :
    ((K.ek d).recs idx).length = (K.e.run idx).countP (fun j => decide (j ∈ d.cs)) := by
  have hji : (K.ek d).jinv = sr2h2qcfw2JinvF d.cs := K.e.withJ_jinv d.cs (L.hcs ▸ L.hnd) L.hlt
  show (sr2h2qcfw2Recs (K.ek d).jinv _ _ _ (K.e.run idx)).length = _
  rw [sr2h2qcfwbsRecs_len, hji]
  refine List.countP_congr fun j _ => ?_
  unfold sr2h2qcfw2JinvF
  by_cases h : j ∈ d.cs <;> simp [h]


theorem cs_ne (L : Sr2h2qcfw2Link G pc K d) (hC : Sr2h2qcfwbsChunkOK G pc) {r : ℕ} (hr : r < d.R)
    {idx : ℕ} (hidx : idx ∈ d.LS r) : d.cs ≠ [] := by
  obtain ⟨j, hj, -⟩ := hC.hact ⟨r, by rw [← L.hR]; exact hr⟩ _ (L.decode_mem hr hidx)
  have hm : j.val ∈ d.cs := by
    rw [L.hcs]; exact List.mem_map.2 ⟨j, hj, rfl⟩
  intro h
  rw [h] at hm
  simp at hm

theorem recs_pos (L : Sr2h2qcfw2Link G pc K d) (hC : Sr2h2qcfwbsChunkOK G pc) {r : ℕ}
    (hr : r < d.R) {idx : ℕ} (hidx : idx ∈ d.LS r) : 1 ≤ ((K.ek d).recs idx).length := by
  rw [L.recs_len]
  obtain ⟨j, hj, hen⟩ := hC.hact ⟨r, by rw [← L.hR]; exact hr⟩ _ (L.decode_mem hr hidx)
  refine List.countP_pos_iff.2 ⟨j.val, (L.run_mem hr hidx _).2 ⟨j, rfl, hen⟩, ?_⟩
  rw [L.hcs]
  exact decide_eq_true (List.mem_map.2 ⟨j, hj, rfl⟩)

theorem scn_le (L : Sr2h2qcfw2Link G pc K d) (hC : Sr2h2qcfwbsChunkOK G pc) {r : ℕ}
    (hr : r < d.R) {idx : ℕ} (hidx : idx ∈ d.LS r) (hs : (K.e.run idx).Pairwise (· ≤ ·))
    (hcsS : d.cs.Pairwise (· < ·)) :
    (K.ek d).scn (sr2h2qcfwbsJl d.cs) (sr2h2qcfwbsJh d.cs) idx ≤ ((K.ek d).recs idx).length := by
  rw [L.recs_len]
  have hne := L.cs_ne hC hr hidx
  have hlen : 0 < d.cs.length := List.length_pos_of_ne_nil hne
  have hJl : sr2h2qcfwbsJl d.cs = d.cs.getD 0 0 := by
    simp [sr2h2qcfwbsJl, Nat.pos_iff_ne_zero.1 hlen]
  have hmem0 : d.cs.getD 0 0 ∈ d.cs := sr2h2qcfw2_getD_mem d.cs hlen
  have hb := sr2h2qcfwbs_cs_bounds hcsS hmem0
  have hjj : sr2h2qcfwbsJl d.cs ≤ sr2h2qcfwbsJh d.cs + 1 := by
    rw [hJl]; unfold sr2h2qcfwbsJh; omega
  have := sr2h2qcfwbsScn_le hs hjj (Q := fun a => a ∈ d.cs) (fun a ha hlo hhi => by
    obtain ⟨jf, rfl, hen⟩ := (L.run_mem hr hidx a).1 ha
    have hcne : (G.pcs pc).cols ≠ [] := by
      intro h; apply hne; rw [L.hcs, h]; rfl
    have hmap : d.cs = (G.pcs pc).cols.map Fin.val := L.hcs
    have hlen2 : d.cs.length = (G.pcs pc).cols.length := by rw [hmap]; simp
    have hjf : jf ∈ (G.pcs pc).cols := by
      refine hC.hcont ⟨r, by rw [← L.hR]; exact hr⟩ _ (L.decode_mem hr hidx) jf hen hcne ?_ ?_
      · have hh : sr2h2qcfwbsJl d.cs = ((G.pcs pc).cols.map Fin.val).getD 0 0 := by rw [hJl, hmap]
        rw [← hh]; exact hlo
      · have : sr2h2qcfwbsJh d.cs = ((G.pcs pc).cols.map Fin.val).getD
            ((G.pcs pc).cols.length - 1) 0 := by
          unfold sr2h2qcfwbsJh; rw [hlen2, hmap]
        rw [← this]; exact hhi
    rw [hmap]; exact List.mem_map.2 ⟨jf, hjf, rfl⟩)
  exact this

end Sr2h2qcfw2Link


theorem sr2h2qcfwbsFl_flatMap_len {β : Type*} (LS : ℕ → List ℕ) (f : ℕ → List β) (R : ℕ) :
    ((sr2h2qcfw2Fl LS R).flatMap f).length = ∑ r ∈ Finset.range R, ((LS r).flatMap f).length := by
  induction R with
  | zero => simp [sr2h2qcfw2Fl]
  | succ R ih => rw [sr2h2qcfw2Fl_succ, List.flatMap_append, List.length_append, ih,
      Finset.sum_range_succ]

theorem sr2h2qcfwbsSum_getD (l : List ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range l.length, f (l.getD m 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

theorem sr2h2qcfwbsList_len_le {l : List ℕ} {f : ℕ → ℕ} (h : ∀ x ∈ l, 1 ≤ f x) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

namespace Sr2h2qcfw2Link

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
  {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {d : Sr2h2qcfw2PcData}

theorem ninc_eq (L : Sr2h2qcfw2Link G pc K d) :
    K.nInc d = ∑ r ∈ Finset.range d.R, ((d.LS r).flatMap (K.ek d).recs).length :=
  sr2h2qcfwbsFl_flatMap_len d.LS _ d.R

theorem lt_le (L : Sr2h2qcfw2Link G pc K d) (hC : Sr2h2qcfwbsChunkOK G pc) :
    sr2h2qcfwbsLT d.LS d.R ≤ K.nInc d := by
  rw [L.ninc_eq]
  unfold sr2h2qcfwbsLT
  refine Finset.sum_le_sum fun r hr => ?_
  rw [List.length_flatMap]
  exact sr2h2qcfwbsList_len_le fun idx hidx => L.recs_pos hC (Finset.mem_range.1 hr) hidx

theorem sc_le (L : Sr2h2qcfw2Link G pc K d) (hC : Sr2h2qcfwbsChunkOK G pc)
    (hs : ∀ r < d.R, ∀ idx ∈ d.LS r, (K.e.run idx).Pairwise (· ≤ ·))
    (hcsS : d.cs.Pairwise (· < ·)) :
    sr2h2qcfwbsSC (K.ek d) (sr2h2qcfwbsJl d.cs) (sr2h2qcfwbsJh d.cs) d.LS d.R ≤ K.nInc d := by
  rw [L.ninc_eq]
  unfold sr2h2qcfwbsSC
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  rw [sr2h2qcfwbsSum_getD, List.length_flatMap]
  refine List.sum_le_sum ?_
  intro idx hidx
  exact L.scn_le hC hr' hidx (hs r hr' idx hidx) hcsS

theorem ninc_le (L : Sr2h2qcfw2Link G pc K d) : K.nInc d ≤ G.pcNPre pc := by
  rw [L.ninc_eq]
  have h2 : ∑ r ∈ Finset.range d.R, ((d.LS r).flatMap (K.ek d).recs).length =
      sr2h2qcfNInc G pc := by
    unfold sr2h2qcfNInc
    rw [L.hR, ← Fin.sum_univ_eq_sum_range
      (fun r => ((d.LS r).flatMap (K.ek d).recs).length) (G.pcs pc).rows.length]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← L.rowRecs r', Multiset.coe_card]
  rw [h2]
  exact sr2h2qcf_nInc_le G pc


theorem run_len_le (L : Sr2h2qcfw2Link G pc K d) {r : ℕ} (hr : r < d.R) {idx : ℕ}
    (hidx : idx ∈ d.LS r) :
    (K.ek d).co ((K.ek d).key idx + 1) - (K.ek d).co ((K.ek d).key idx) ≤ K.e.n := by
  have hnd := (L.hrun ⟨r, by rw [← L.hR]; exact hr⟩ _ (L.decode_mem hr hidx)).1
  rw [← L.hrunI r hr idx hidx] at hnd
  have hsub : K.e.run idx ⊆ List.range K.e.n := fun a ha => by
    obtain ⟨jf, rfl, -⟩ := (L.run_mem hr hidx a).1 ha
    exact List.mem_range.2 (by rw [L.hn]; exact jf.isLt)
  have := (hnd.subperm hsub).length_le
  rw [List.length_range] at this
  have e : (K.e.run idx).length = (K.ek d).co ((K.ek d).key idx + 1) - (K.ek d).co ((K.ek d).key idx) := by
    simp [Sr2h2qcfw2Env.run]; rfl
  omega

end Sr2h2qcfw2Link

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
# Part W time (binary-search variant): one piece (`ModSr2Hub2PlanQCoreFRamZDWPc`)

Prefix `sr2h2qcfzdw`. `sr2h2qcfzdw_pcT_le`: the time of a piece is at most `10^4 (lg+1)^2 (R + J + nInc + n + 1)`, where `lg + 1 ≥ size n`,
given the counts: `cc ≤ 2n`, the slab run has at most `n` entries, cell runs have at most `n` entries, and the layer count and the scanned count are at most `nInc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzdw_LBT_le {n g : ℕ} (hg1 : 1 ≤ g) (hg : Nat.size n ≤ g) :
    sr2h2qcfwbsLBT n ≤ 600 * (g * g) := by
  unfold sr2h2qcfwbsLBT
  have h1 : Nat.size n * Nat.size n ≤ g * g := Nat.mul_le_mul hg hg
  have h2 : 1 ≤ g * g := Nat.mul_le_mul hg1 hg1
  nlinarith

/-- The time of a piece. -/
theorem sr2h2qcfzdw_pcT_le {lim : Limits} (K : Sr2h2qcfw2Glob lim) (dd : Sr2h2qcfw2PcData) {g : ℕ}
    (hg1 : 1 ≤ g) (hg : Nat.size K.e.n ≤ g)
    (hcc : dd.cc ≤ 2 * K.e.n) (hsC : dd.sCnt ≤ K.e.n)
    (hlen : ∀ r < dd.R, ∀ m < (dd.LS r).length,
      (K.ek dd).co ((K.ek dd).key ((dd.LS r).getD m 0) + 1) -
        (K.ek dd).co ((K.ek dd).key ((dd.LS r).getD m 0)) ≤ K.e.n)
    (hLT : sr2h2qcfwbsLT dd.LS dd.R ≤ K.nInc dd)
    (hSC : sr2h2qcfwbsSC (K.ek dd) (sr2h2qcfwbsJl dd.cs) (sr2h2qcfwbsJh dd.cs) dd.LS dd.R ≤ K.nInc dd) :
    sr2h2qcfwbsPcT K dd ≤ 10000 * (g * g) * (dd.R + dd.J + K.nInc dd + K.e.n + 1) := by
  have hrows := sr2h2qcfwbsRowsT_le (K.ek dd) (sr2h2qcfwbsJl dd.cs) (sr2h2qcfwbsJh dd.cs) dd.LS
    dd.R K.e.n hlen
  have hLB := sr2h2qcfzdw_LBT_le hg1 hg
  unfold sr2h2qcfwbsPcT sr2h2qcfwbsIncPassT sr2h2qcfw2HalfT sr2h2qcfw2JSetT sr2h2qcfw2PcBT
    sr2h2qcfw2CopyT sr2h2qcfw2SlabFT sr2h2qcfw2HdrT
  rw [← Sr2h2qcfw2PcData.J_def] 
  have hgg : 1 ≤ g * g := Nat.one_le_iff_ne_zero.2 (by positivity)
  set G2 := g * g with hG2
  set NI := K.nInc dd
  have h1 : (2 * sr2h2qcfwbsLBT K.e.n + 2270) * sr2h2qcfwbsLT dd.LS dd.R ≤
      (1200 * G2 + 2270 * G2) * NI :=
    Nat.mul_le_mul (by omega) hLT
  have h2 : 810 * sr2h2qcfwbsSC (K.ek dd) (sr2h2qcfwbsJl dd.cs) (sr2h2qcfwbsJh dd.cs) dd.LS dd.R ≤
      810 * NI := by omega
  have e1 : 1 * dd.R ≤ G2 * dd.R := Nat.mul_le_mul_right _ hgg
  have e2 : 1 * dd.J ≤ G2 * dd.J := Nat.mul_le_mul_right _ hgg
  have e3 : 1 * NI ≤ G2 * NI := Nat.mul_le_mul_right _ hgg
  have e4 : 1 * K.e.n ≤ G2 * K.e.n := Nat.mul_le_mul_right _ hgg
  have e5 : 1 ≤ G2 := hgg
  have hR := hrows
  have : 10000 * G2 * (dd.R + dd.J + NI + K.e.n + 1) =
      10000 * (G2 * dd.R) + 10000 * (G2 * dd.J) + 10000 * (G2 * NI) + 10000 * (G2 * K.e.n) +
        10000 * G2 := by ring
  rw [this]
  have h3 : (1200 * G2 + 2270 * G2) * NI = 3470 * (G2 * NI) := by ring
  rw [h3] at h1
  omega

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
# Part W time (binary-search variant): a piece against `sr2h2qcfLocG` (`ModSr2Hub2PlanQCoreFRamZDWk`)

Prefix `sr2h2qcfzdw`. `sr2h2qcfzdw_piece_le`: for a piece linked to the geometry whose geometry is chunk-OK, `PcT + 1100 ≤ 11 (lg+1)^2 · LocG`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzdw_piece_le {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {dd : Sr2h2qcfw2PcData}
    (L : Sr2h2qcfw2Link G pc K dd) (hC : Sr2h2qcfwbsChunkOK G pc) {g : ℕ} (hg1 : 1 ≤ g)
    (hg : Nat.size E.x.n ≤ g) (hn1 : 1 ≤ E.x.n) (hcc : dd.cc ≤ 2 * K.e.n) (hsC : dd.sCnt ≤ K.e.n)
    (hs : ∀ r < dd.R, ∀ idx ∈ dd.LS r, (K.e.run idx).Pairwise (· ≤ ·)) :
    sr2h2qcfwbsPcT K dd + 1100 ≤ 11 * (g * g) * sr2h2qcfLocG G pc := by
  have hcsS : dd.cs.Pairwise (· < ·) := by rw [L.hcs]; exact hC.hsort
  have hn := L.hn
  have hpc := sr2h2qcfzdw_pcT_le K dd hg1 (by rw [hn]; exact hg) hcc hsC
    (fun r hr m hm => L.run_len_le hr (List.getD_eq_getElem _ _ hm ▸ List.getElem_mem hm))
    (L.lt_le hC) (L.sc_le hC hs hcsS)
  have hninc := L.ninc_le
  have hR := L.hR
  have hJ : dd.J = (G.pcs pc).cols.length := by
    show dd.cs.length = _
    rw [L.hcs]; simp
  have hloc : 1000 * (dd.R + dd.J + G.pcNPre pc + K.e.n + 1) ≤ sr2h2qcfLocG G pc := by
    unfold sr2h2qcfLocG
    rw [hR, hJ, hn]
    nlinarith [Nat.zero_le ((G.pcs pc).rows.length * (G.pcs pc).cols.length),
      Nat.zero_le ((G.pcs pc).rows.length * (G.pcs pc).slab.length),
      Nat.zero_le ((G.pcs pc).cols.length * (G.pcs pc).slab.length), Nat.zero_le (G.pcEOut pc),
      Nat.zero_le (G.pcLOut pc), Nat.zero_le (2 ^ ((G.pcs pc).wRed + (G.pcs pc).s)),
      Nat.zero_le (G.pcIw2 pc), Nat.zero_le (G.pcSol2 pc), Nat.zero_le (G.pcs pc).slab.length]
  have hgg : 1 ≤ g * g := Nat.mul_le_mul hg1 hg1
  have hX : dd.R + dd.J + K.nInc dd + K.e.n + 1 ≤ dd.R + dd.J + G.pcNPre pc + K.e.n + 1 := by
    omega
  have h1 : 10000 * (g * g) * (dd.R + dd.J + K.nInc dd + K.e.n + 1) ≤
      10 * (g * g) * (1000 * (dd.R + dd.J + G.pcNPre pc + K.e.n + 1)) := by
    have := Nat.mul_le_mul_left (10000 * (g * g)) hX
    nlinarith
  have h2 : 10 * (g * g) * (1000 * (dd.R + dd.J + G.pcNPre pc + K.e.n + 1)) ≤
      10 * (g * g) * sr2h2qcfLocG G pc := Nat.mul_le_mul_left _ hloc
  have h3 : 1100 ≤ g * g * sr2h2qcfLocG G pc := by
    have : 2000 ≤ sr2h2qcfLocG G pc := by omega
    nlinarith
  nlinarith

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
# Hub planner core, stage F RAM, part C: pure list semantics (`ModSr2Hub2PlanQCoreFRamCMath`)

Prefix `sr2h2qcfc`. Two-word records `[τ, j, 0, 0, 0, 0]` (width 6 so that R's sort/dedup apply).
`sr2h2qcfc_sort_dd`: the deduplicated sort of an emit list is the tuple-by-tuple list of the sorted
sets, when the members agree.
-/

namespace APSPResearch.Modular.SharedRows

/-- The record of `(τ, j)`. -/
def sr2h2qcfcRec (τ j : ℕ) : List ℤ := [(τ : ℤ), (j : ℤ), 0, 0, 0, 0]

/-- The sorted-set list: tuple by tuple. -/
def sr2h2qcfcAll (nT : ℕ) (C : ℕ → List ℕ) : List (List ℤ) :=
  (List.range nT).flatMap fun τ => (C τ).map (sr2h2qcfcRec τ)

/-- The emit list: for each tuple, each item `x` of its `items`, each name of `run x`. -/
def sr2h2qcfcEmit {α : Type*} (nT : ℕ) (items : ℕ → List α) (run : α → List ℕ) : List (List ℤ) :=
  (List.range nT).flatMap fun τ => (items τ).flatMap fun x => (run x).map (sr2h2qcfcRec τ)

theorem sr2h2qcfc_rec_lt_j {τ a b : ℕ} (h : a < b) : sr2h2qcfcRec τ a < sr2h2qcfcRec τ b := by
  change List.Lex (· < ·) _ _
  exact List.Lex.cons (List.Lex.rel (by exact_mod_cast h))

theorem sr2h2qcfc_rec_lt_tup {τ τ' a b : ℕ} (h : τ < τ') : sr2h2qcfcRec τ a < sr2h2qcfcRec τ' b := by
  change List.Lex (· < ·) _ _
  exact List.Lex.rel (by exact_mod_cast h)

theorem sr2h2qcfc_all_sorted (nT : ℕ) (C : ℕ → List ℕ) (hC : ∀ τ, (C τ).Pairwise (· < ·)) :
    (sr2h2qcfcAll nT C).Pairwise (· < ·) := by
  unfold sr2h2qcfcAll
  rw [List.pairwise_flatMap]
  refine ⟨fun τ _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hC τ).imp fun h => sr2h2qcfc_rec_lt_j h
  · have := List.pairwise_lt_range (n := nT)
    refine this.imp_of_mem fun {a b} ha hb hab => ?_
    intro z hz1 w hw
    simp only [List.mem_map] at hz1 hw
    obtain ⟨x, -, rfl⟩ := hz1
    obtain ⟨y, -, rfl⟩ := hw
    exact sr2h2qcfc_rec_lt_tup hab


theorem sr2h2qcfc_mem_all {nT : ℕ} {C : ℕ → List ℕ} {y : List ℤ} :
    y ∈ sr2h2qcfcAll nT C ↔ ∃ τ < nT, ∃ j ∈ C τ, y = sr2h2qcfcRec τ j := by
  unfold sr2h2qcfcAll
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, j, hj, rfl⟩; exact ⟨τ, hτ, j, hj, rfl⟩
  · rintro ⟨τ, hτ, j, hj, rfl⟩; exact ⟨τ, hτ, j, hj, rfl⟩

theorem sr2h2qcfc_mem_emit {α : Type*} {nT : ℕ} {items : ℕ → List α} {run : α → List ℕ}
    {y : List ℤ} : y ∈ sr2h2qcfcEmit nT items run ↔
      ∃ τ < nT, ∃ x ∈ items τ, ∃ j ∈ run x, y = sr2h2qcfcRec τ j := by
  unfold sr2h2qcfcEmit
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, x, hx, j, hj, rfl⟩; exact ⟨τ, hτ, x, hx, j, hj, rfl⟩
  · rintro ⟨τ, hτ, x, hx, j, hj, rfl⟩; exact ⟨τ, hτ, x, hx, j, hj, rfl⟩

/-- The deduplicated sort of the emit list is the sorted-set list. -/
theorem sr2h2qcfc_sort_dd {α : Type*} (nT : ℕ) (items : ℕ → List α) (run : α → List ℕ)
    (C : ℕ → List ℕ) (hC : ∀ τ, (C τ).Pairwise (· < ·))
    (hmem : ∀ τ < nT, ∀ j, (∃ x ∈ items τ, j ∈ run x) ↔ j ∈ C τ)
    (S : List (List ℤ)) (hS : ∀ y, y ∈ S ↔ y ∈ sr2h2qcfcEmit nT items run) :
    sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S) = sr2h2qcfcAll nT C := by
  refine sr2h2qcfrr_dd_eq _ _ ?_ (sr2h2qcfc_all_sorted nT C hC) fun y => ?_
  · exact List.pairwise_insertionSort _ _
  · unfold APSPResearch.Frontier.h2Q3NSorted
    rw [(List.perm_insertionSort _ S).mem_iff, hS, sr2h2qcfc_mem_emit, sr2h2qcfc_mem_all]
    constructor
    · rintro ⟨τ, hτ, x, hx, j, hj, rfl⟩
      exact ⟨τ, hτ, j, (hmem τ hτ j).1 ⟨x, hx, hj⟩, rfl⟩
    · rintro ⟨τ, hτ, j, hj, rfl⟩
      obtain ⟨x, hx, hj'⟩ := (hmem τ hτ j).2 hj
      exact ⟨τ, hτ, x, hx, j, hj', rfl⟩


section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The enabled names of a row, ascending (the run of the cell index). -/
def sr2h2qcfcColRun (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : List ℕ :=
  ((List.finRange E.x.n).filter fun j => sr2hpcEn E sub x.2 j).map Fin.val

/-- The slab reads proposed by a row, in read order. -/
def sr2h2qcfcSlabRun (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : List ℕ :=
  ((List.finRange E.R).filter fun r => decide (E.readBlk r = x.1.1)).map
    fun r => (E.readI r).val

theorem sr2h2qcfc_cols_sorted (τ : ℕ) :
    ((sr2hpcCols E sub Fr lab τ).map Fin.val).Pairwise (· < ·) := by
  unfold sr2hpcCols
  rw [List.pairwise_map]
  have := (List.pairwise_lt_finRange E.x.n).filter
    (fun j => (sr2hpcRows E sub Fr lab τ).any fun x => sr2hpcEn E sub x.2 j)
  exact this

theorem sr2h2qcfc_slab_sorted (τ : ℕ) :
    ((sr2hpcSlab E sub Fr lab τ).map Fin.val).Pairwise (· < ·) := by
  unfold sr2hpcSlab
  rw [List.pairwise_map]
  exact (List.pairwise_lt_finRange E.x.n).filter _

theorem sr2h2qcfc_cols_mem (τ : ℕ) (j : ℕ) :
    (∃ x ∈ sr2hpcRows E sub Fr lab τ, j ∈ sr2h2qcfcColRun E sub x) ↔
      j ∈ (sr2hpcCols E sub Fr lab τ).map Fin.val := by
  unfold sr2h2qcfcColRun sr2hpcCols
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, j', ⟨hj, rfl⟩⟩
    exact ⟨j', ⟨x, hx, hj⟩, rfl⟩
  · rintro ⟨j', ⟨x, hx, hj⟩, rfl⟩
    exact ⟨x, hx, j', ⟨hj, rfl⟩⟩

theorem sr2h2qcfc_slab_mem (τ : ℕ) (i : ℕ) :
    (∃ x ∈ sr2hpcRows E sub Fr lab τ, i ∈ sr2h2qcfcSlabRun E x) ↔
      i ∈ (sr2hpcSlab E sub Fr lab τ).map Fin.val := by
  unfold sr2h2qcfcSlabRun sr2hpcSlab
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, r, hb, rfl⟩
    exact ⟨E.readI r, ⟨x, hx, r, hb, rfl⟩, rfl⟩
  · rintro ⟨i', ⟨x, hx, r, hb, rfl⟩, rfl⟩
    exact ⟨x, hx, r, hb, rfl⟩

end Geo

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
# Part W (binary-search variant): layers of a canonical piece (`ModSr2Hub2PlanQCoreFRamWBsZGeo`)

Prefix `sr2h2qcfwbs`. Every layer of a merged piece `sr2hp2cPiece` is a row of its tuple with an enabled name in the piece's column chunk
(`sr2h2qcfwbsGeo_lay`), and the column chunk is a chunk of the strictly sorted columns of the tuple (`sr2h2qcfwbsGeo_cols`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfwbsTagM_mem {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (acc : ℕ)
    {y : α × ℕ} (hy : y ∈ sr2hp2cTagM m cap l acc) : y.1 ∈ l := by
  induction l generalizing acc with
  | nil => simp [sr2hp2cTagM] at hy
  | cons a t ih =>
    simp only [sr2hp2cTagM, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · exact List.mem_cons_of_mem _ (ih _ hy)

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfwbsGeo_lay (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ)
    (r' : Fin (sr2hp2cPiece E sub Fr lab k).rows.length)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ ((sr2hp2cPiece E sub Fr lab k).rows.get r').2) :
    x ∈ sr2hpcRows E sub Fr lab k.1.val ∧
      ∃ j ∈ (sr2hp2cPiece E sub Fr lab k).cols, sr2hpcEn E sub x.2 j = true := by
  have hr : (sr2hp2cPiece E sub Fr lab k).rows.get r' ∈
      sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2 := List.get_mem _ r'
  generalize (sr2hp2cPiece E sub Fr lab k).rows.get r' = row at hr hx
  unfold sr2hp2cRowsK sr2hpcCh at hr
  have hr2 := List.mem_of_mem_drop (List.mem_of_mem_take hr)
  unfold sr2hp2cRowPcs at hr2
  rw [List.mem_flatMap] at hr2
  obtain ⟨v, -, hv⟩ := hr2
  rw [List.mem_map] at hv
  obtain ⟨cl, -, hcl⟩ := hv
  rw [← hcl] at hx
  simp only [sr2hp2cLayCh, sr2hp2cMCh, List.mem_map, List.mem_filter] at hx
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx
  have h1 := sr2h2qcfwbsTagM_mem _ _ _ _ hy
  unfold sr2hp2cLays at h1
  rw [List.mem_filter, Bool.and_eq_true, List.any_eq_true] at h1
  obtain ⟨hy1, -, ⟨j, hj, hj2⟩⟩ := h1
  exact ⟨hy1, j, hj, hj2⟩

theorem sr2h2qcfwbsGeo_cont (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ)
    (r' : Fin (sr2hp2cPiece E sub Fr lab k).rows.length)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ ((sr2hp2cPiece E sub Fr lab k).rows.get r').2) {j : Fin E.x.n}
    (hj : sr2hpcEn E sub x.2 j = true)
    (hne : (sr2hp2cPiece E sub Fr lab k).cols ≠ [])
    (hlo : ((sr2hp2cPiece E sub Fr lab k).cols.map Fin.val).getD 0 0 ≤ j.val)
    (hhi : j.val ≤ ((sr2hp2cPiece E sub Fr lab k).cols.map Fin.val).getD
      ((sr2hp2cPiece E sub Fr lab k).cols.length - 1) 0) :
    j ∈ (sr2hp2cPiece E sub Fr lab k).cols := by
  have hxr := (sr2h2qcfwbsGeo_lay E sub Fr lab k r' hx).1
  have hjC : j ∈ sr2hpcCols E sub Fr lab k.1.val := by
    unfold sr2hpcCols
    rw [List.mem_filter]
    exact ⟨List.mem_finRange j, List.any_eq_true.2 ⟨x, hxr, hj⟩⟩
  have hcols : (sr2hp2cPiece E sub Fr lab k).cols =
      ((sr2hpcCols E sub Fr lab k.1.val).drop ((k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val))).take
        (sr2hpcBC (sr2hpcParT E lab k.1.val)) := rfl
  set a := (k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val)
  set b := sr2hpcBC (sr2hpcParT E lab k.1.val)
  have hmap : (sr2hp2cPiece E sub Fr lab k).cols.map Fin.val =
      (((sr2hpcCols E sub Fr lab k.1.val).map Fin.val).drop a).take b := by
    rw [hcols, List.map_take, List.map_drop]
  have hsorted := sr2h2qcfc_cols_sorted E sub Fr lab k.1.val
  have hne' : (((sr2hpcCols E sub Fr lab k.1.val).map Fin.val).drop a).take b ≠ [] := by
    rw [← hmap]; simpa using hne
  have hlen : ((sr2hp2cPiece E sub Fr lab k).cols.map Fin.val).length =
      (sr2hp2cPiece E sub Fr lab k).cols.length := by simp
  rw [hmap] at hlo hhi
  rw [← hlen] at hhi
  rw [hmap] at hhi
  have := sr2h2qcfwbsChunk_contig hsorted a b hne' (j := j.val)
    (List.mem_map.2 ⟨j, hjC, rfl⟩) hlo hhi
  rw [← hmap] at this
  obtain ⟨j2, hj2, hj2e⟩ := List.mem_map.1 this
  have : j2 = j := Fin.ext hj2e
  rwa [this] at hj2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part W (binary-search variant): the canonical geometry is chunk-OK (`ModSr2Hub2PlanQCoreFRamWBsZOk`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbs_chunkOK`: for the merged geometry `S.geo2 orig ξ` of a selection, every piece satisfies `Sr2h2qcfwbsChunkOK`
(activity from `sr2hp2cLays`, contiguity from the chunking of the strictly sorted `sr2hpcCols`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfwbs_chunkOK {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)
    {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin (S.geo2 orig ξ).nPc) : Sr2h2qcfwbsChunkOK (S.geo2 orig ξ) pc := by
  have hen : ∀ (x : (S.geo2 orig ξ).Lay) (j : Fin E.x.n),
      Sr2h2qcfwbsEn (S.geo2 orig ξ) x j ↔ sr2hpcEn E S.sub x.2 j = true := by
    intro x j
    simp only [Sr2h2qcfwbsEn, sr2hpcEn, decide_eq_true_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro r' x hx
    obtain ⟨-, j, hj, hj2⟩ := sr2h2qcfwbsGeo_lay E S.sub S.Fr S.dat.lab (S.keys2.get pc) r' hx
    exact ⟨j, hj, (hen x j).2 hj2⟩
  · intro r' x hx j hj hne hlo hhi
    exact sr2h2qcfwbsGeo_cont E S.sub S.Fr S.dat.lab (S.keys2.get pc) r' hx ((hen x j).1 hj)
      hne hlo hhi
  · have h := sr2h2qcfc_cols_sorted E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val
    have hc : ((S.geo2 orig ξ).pcs pc).cols =
        ((sr2hpcCols E S.sub S.Fr S.dat.lab (S.keys2.get pc).1.val).drop
          (((S.keys2.get pc).2.2.2 / 2) * sr2hpcBC (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val))).take
          (sr2hpcBC (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val)) := rfl
    rw [hc, List.map_take, List.map_drop]
    exact h.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part W time (binary-search variant): the budget (`ModSr2Hub2PlanQCoreFRamZDWMain`)

Prefix `sr2h2qcfzdw`.

`sr2h2qcfzd_w_time`: for `n ≥ N0` (with `N1 ≤ N0`), if the pieces of part W are linked to the merged geometry `S.geo2 orig S.Fr.ξ`
(`Sr2h2qcfw2Link` for every key `k < nPc`, `K.nPc = nPc`), with the layer cell runs sorted (`hrunS`, the same fact as `sr2h2qcfwbsBody_meets`) and the
two counting facts `cc ≤ 2 n` (the key's chunk index) and `sCnt ≤ n` (slab run of a tuple), then
`K.bsBodyT dd ≤ sr2plBudget 16000 (kk + 1) srCeilExp2Q n` (`K.bsBodyT` of `ModSr2Hub2PlanQCoreFRamWBsBody`).
Activity, contiguity, sortedness of `dd.cs` and `nInc ≤ pcNPre` are proved (`ModSr2Hub2PlanQCoreFRamWBsZ{Geo,Ok,Rec}`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzdw_arith {g S n T0 : ℕ} (hg : 1 ≤ g) (h : T0 ≤ 11 * (g * g) * S) :
    T0 + (n * 412 + 100) + 3000 ≤ 500 * g * (g * S + 8 * (n + 1)) := by
  have e1 : 11 * (g * g) * S ≤ 500 * (g * g) * S := by
    have := Nat.zero_le (g * g * S); nlinarith
  have e2 : 500 * g * (8 * (n + 1)) ≥ n * 412 + 100 + 3000 := by nlinarith
  have e3 : 500 * g * (g * S + 8 * (n + 1)) = 500 * (g * g) * S + 500 * g * (8 * (n + 1)) := by ring
  omega

theorem sr2h2qcfzdw_core {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)
    (hch : ∀ pc, Sr2h2qcfwbsChunkOK G pc) (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData)
    {g : ℕ} (hg1 : 1 ≤ g) (hsz : Nat.size E.x.n ≤ g) (hn1 : 1 ≤ E.x.n)
    (hnPc : K.nPc = G.nPc) (hnK : K.e.n = E.x.n)
    (hlink : ∀ k (hk : k < G.nPc), Sr2h2qcfw2Link G ⟨k, hk⟩ K (dd k))
    (hcs : ∀ k < K.nPc, (dd k).cc ≤ 2 * K.e.n ∧ (dd k).sCnt ≤ K.e.n)
    (hrs : ∀ k < K.nPc, ∀ r < (dd k).R, ∀ idx ∈ (dd k).LS r, (K.e.run idx).Pairwise (· ≤ ·)) :
    K.bsBodyT dd ≤ 500 * g * (g * ∑ pc, sr2h2qcfLocG G pc + 8 * (E.x.n + 1)) := by
  have hpiece : ∀ k < G.nPc, sr2h2qcfwbsPcT K (dd k) + 1100 ≤
      11 * (g * g) * (if h : k < G.nPc then sr2h2qcfLocG G ⟨k, h⟩ else 0) := by
    intro k hk
    rw [dif_pos hk]
    have hcs' := hcs k (by omega)
    exact sr2h2qcfzdw_piece_le (hlink k hk) (hch _) hg1 hsz hn1 hcs'.1 hcs'.2 (hrs k (by omega))
  have hsum : ∑ k ∈ Finset.range G.nPc, (sr2h2qcfwbsPcT K (dd k) + 1100) ≤
      11 * (g * g) * ∑ pc, sr2h2qcfLocG G pc := by
    calc _ ≤ ∑ k ∈ Finset.range G.nPc, 11 * (g * g) *
          (if h : k < G.nPc then sr2h2qcfLocG G ⟨k, h⟩ else 0) :=
          Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
      _ = 11 * (g * g) * ∑ pc, sr2h2qcfLocG G pc := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < G.nPc then
            sr2h2qcfLocG G ⟨k, h⟩ else 0) G.nPc]
          refine Finset.sum_congr rfl fun pc _ => ?_
          simp
  unfold Sr2h2qcfw2Glob.bsBodyT
  rw [hnPc, hnK]
  unfold sr2h2qcfw2ParBT
  exact sr2h2qcfzdw_arith hg1 hsum

theorem sr2h2qcfzdw_real {g S n k₀ : ℕ} (hn : 1 ≤ n) (hg100 : 101 ≤ g)
    (hS : (S : ℝ) ≤ (g : ℝ) ^ k₀ * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) :
    ((g * S + 8 * (n + 1) : ℕ) : ℝ) ≤ (g : ℝ) ^ (k₀ + 2) *
      (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
  have hb1 : (1 : ℝ) ≤ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
    have : (1 : ℚ) ≤ srPrimaryBill2 + sr2hb2Delta := by
      norm_num [srPrimaryBill2, sr2hb2Delta, srTarget2, srBillMargin]
    exact_mod_cast this
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnb : (n : ℝ) ≤ (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR hb1
  generalize (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) = nb at hS hnb ⊢
  have hg100' : (101 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg100
  have hgk : (1 : ℝ) ≤ (g : ℝ) ^ (k₀ + 1) := one_le_pow₀ (by linarith)
  have hnb0 : (0 : ℝ) ≤ nb := by linarith
  push_cast
  calc (g : ℝ) * (S : ℝ) + 8 * ((n : ℝ) + 1) ≤ (g : ℝ) * ((g : ℝ) ^ k₀ * nb) + 16 * nb := by
        have := mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ g)
        nlinarith
    _ = ((g : ℝ) ^ (k₀ + 1) + 16) * nb := by ring
    _ ≤ (g : ℝ) ^ (k₀ + 2) * nb := by
        refine mul_le_mul_of_nonneg_right ?_ hnb0
        have : (g : ℝ) ^ (k₀ + 2) = (g : ℝ) ^ (k₀ + 1) * g := by ring
        rw [this]; nlinarith


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K: the output specification (`ModSr2Hub2PlanQCoreFRamKSpec`)

Prefix `sr2h2qcfk`. The three flat word lists that part K writes (read by part W, see
`ModSr2Hub2PlanQCoreFRamCW` section 3):
* `sr2h2qcfkKeyW`: 6 words per key of `sr2hp2cKeys` `(tau, b, cr, cc, rowLo, rowCnt)`;
* `sr2h2qcfkPrwW`: 3 words per packed row `(v, layLo, layCnt)` of every block `(tau, c)` in `sr2h2qcfkTC`
  order (blocks of column chunks), `layLo` a global index into the layer records;
* `sr2h2qcfkLayW`: 4 words per layer `(R.1, R.2, D.1, D.2)`, in the same order.
`rowLo` of a key is a global index into `PRW`: the rows of the key `(tau, cr, cc)` are the chunk `cr` of the
block `(tau, cc / 2)` (both slab halves `cc = 2c, 2c+1` share the rows).
-/


namespace APSPResearch.Modular.SharedRows

section Spec

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The blocks `(tau, c)` in order. -/
noncomputable def sr2h2qcfkTC : List (ℕ × ℕ) :=
  (List.range lab.nT).flatMap fun τ =>
    (List.range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)))).map
      fun c => (τ, c)

/-- Number of packed rows of block `p`. -/
noncomputable def sr2h2qcfkNR (p : ℕ × ℕ) : ℕ := (sr2hp2cRowPcs E sub Fr lab p.1 p.2).length

/-- Number of layers of block `p`. -/
noncomputable def sr2h2qcfkNL (p : ℕ × ℕ) : ℕ :=
  ((sr2hp2cRowPcs E sub Fr lab p.1 p.2).map fun r => r.2.length).sum

/-- First global row index of the `i`-th block. -/
noncomputable def sr2h2qcfkRowOff (i : ℕ) : ℕ :=
  (((sr2h2qcfkTC E sub Fr lab).take i).map (sr2h2qcfkNR E sub Fr lab)).sum

/-- First global layer index of the `i`-th block. -/
noncomputable def sr2h2qcfkLayOff (i : ℕ) : ℕ :=
  (((sr2h2qcfkTC E sub Fr lab).take i).map (sr2h2qcfkNL E sub Fr lab)).sum

/-- The `PRW` words of the `i`-th block. -/
noncomputable def sr2h2qcfkPrwB (i : ℕ) : List ℕ :=
  let p := (sr2h2qcfkTC E sub Fr lab).getD i (0, 0)
  let rows := sr2hp2cRowPcs E sub Fr lab p.1 p.2
  (List.range rows.length).flatMap fun r =>
    [((rows[r]?.map fun x => x.1.val).getD 0),
     sr2h2qcfkLayOff E sub Fr lab i + ((rows.take r).map fun x => x.2.length).sum,
     ((rows[r]?.map fun x => x.2.length).getD 0)]

/-- All `PRW` words. -/
noncomputable def sr2h2qcfkPrwW : List ℕ :=
  (List.range (sr2h2qcfkTC E sub Fr lab).length).flatMap (sr2h2qcfkPrwB E sub Fr lab)

/-- All layer words. -/
noncomputable def sr2h2qcfkLayW : List ℕ :=
  (sr2h2qcfkTC E sub Fr lab).flatMap fun p =>
    (sr2hp2cRowPcs E sub Fr lab p.1 p.2).flatMap fun r =>
      r.2.flatMap fun x => [x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val]

/-- The key words. -/
noncomputable def sr2h2qcfkKeyW : List ℕ :=
  (sr2hp2cKeys E sub Fr lab).flatMap fun k =>
    [k.1.val, k.2.1.val, k.2.2.1, k.2.2.2,
     sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2)) +
       k.2.2.1 * sr2hpcBR (sr2hpcParT E lab k.1.val),
     (sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2).length]

end Spec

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
# Part W bridges, the four hypotheses left by `sr2h2qcfzd_w_time` (`ModSr2Hub2PlanQCoreFRamZB3`)

Prefix `sr2h2qcfzb`. Pure geometry: `cc < 2 n` for the keys, `|slab τ| ≤ n`, the cell runs `sr2h2qcfcColRun` are sorted.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem sr2h2qcfzb_nch_le {l b : ℕ} (hb : 0 < b) : (l + b - 1) / b ≤ l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp; exact Or.inr hb
  · rw [Nat.div_le_iff_le_mul_add_pred hb]
    have : l ≤ b * l := Nat.le_mul_of_pos_left _ hb
    omega

theorem sr2h2qcfzb_cols_len (τ : ℕ) : (sr2hpcCols E sub Fr lab τ).length ≤ E.x.n := by
  unfold sr2hpcCols
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2h2qcfzb_slab_len (τ : ℕ) : (sr2hpcSlab E sub Fr lab τ).length ≤ E.x.n := by
  unfold sr2hpcSlab
  exact (List.length_filter_le _ _).trans (by simp)


/-- `nCh ≤ n`. -/
theorem sr2h2qcfzb_nCh_le (τ : ℕ) :
    sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) ≤ E.x.n := by
  unfold sr2hpcNCh
  exact (sr2h2qcfzb_nch_le (sr2hpc_BC_pos _)).trans (sr2h2qcfzb_cols_len τ)

/-- **`cc ≤ 2 n`**: every key has `cc < 2 · nCh ≤ 2 n`. -/
theorem sr2h2qcfzb_cc_le {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hp2cKeys E sub Fr lab) : k.2.2.2 ≤ 2 * E.x.n := by
  unfold sr2hp2cKeys at hk
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_finRange, true_and,
    Option.map_eq_some_iff] at hk
  obtain ⟨τ, cc, hcc, cr, hcr, b, hb, rfl⟩ := hk
  have := sr2h2qcfzb_nCh_le (E := E) (sub := sub) (Fr := Fr) (lab := lab) τ.val
  show cc ≤ _
  omega



end Geo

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
# Part W bridges, indexing into the flat output lists of K (`ModSr2Hub2PlanQCoreFRamZB4`)

Prefix `sr2h2qcfzb`. Generic `flatMap` indexing, then: word `t` of key `kk` in `sr2h2qcfkKeyW`; word `t` of the packed row
`RowOff i + r` of block `i` in `sr2h2qcfkPrwW`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_flat_get {α β : Type _} (l : List α) (f : α → List β) :
    ∀ (i : ℕ) (hi : i < l.length) (m : ℕ) (hm : m < (f l[i]).length),
      (l.flatMap f)[((l.take i).map fun a => (f a).length).sum + m]? = (f l[i])[m]? :=
  RamLib.getElem?_flatMap_take l f

theorem sr2h2qcfzb_flat_fixed {α β : Type _} (l : List α) (f : α → List β) (w : ℕ)
    (hf : ∀ a ∈ l, (f a).length = w) (i : ℕ) (hi : i < l.length) (t : ℕ) (ht : t < w) :
    (l.flatMap f)[w * i + t]? = (f l[i])[t]? := by
  have h1 : ((l.take i).map fun a => (f a).length).sum = w * i := by
    have : (l.take i).map (fun a => (f a).length) = List.replicate i w := by
      apply List.ext_getElem
      · simp; omega
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
        exact hf _ (List.getElem_mem _)
    rw [this]; simp [mul_comm]
  have := sr2h2qcfzb_flat_get l f i hi t (by rw [hf _ (List.getElem_mem hi)]; exact ht)
  rwa [h1] at this


theorem sr2h2qcfzb_seg_of_get {μ : ℕ → ℤ} {a : ℕ} {l : List ℕ} (h : SegN μ a l) {i x : ℕ}
    (hi : l[i]? = some x) : μ (a + i) = (x : ℤ) := by
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.1 hi
  rw [h.getElem hlt, hx]

section Keys

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The six words of a key (as in `sr2h2qcfkKeyW`). -/
noncomputable def sr2h2qcfzbKw (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) : List ℕ :=
  [k.1.val, k.2.1.val, k.2.2.1, k.2.2.2,
     sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2)) +
       k.2.2.1 * sr2hpcBR (sr2hpcParT E lab k.1.val),
     (sr2hp2cRowsK E sub Fr lab k.1.val k.2.2.1 k.2.2.2).length]

theorem sr2h2qcfzb_keyW_eq : sr2h2qcfkKeyW E sub Fr lab =
    (sr2hp2cKeys E sub Fr lab).flatMap (sr2h2qcfzbKw sub Fr lab) := rfl

/-- Word `t < 6` of key `kk`. -/
theorem sr2h2qcfzb_key_word {μ : ℕ → ℤ} {KEYS : ℕ} (hK : SegN μ KEYS (sr2h2qcfkKeyW E sub Fr lab))
    {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) {t : ℕ} (ht : t < 6) :
    μ (KEYS + 6 * kk + t) = (((sr2h2qcfzbKw sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk])).getD t 0 : ℕ) : ℤ) := by
  have h1 := sr2h2qcfzb_flat_fixed (sr2hp2cKeys E sub Fr lab) (sr2h2qcfzbKw sub Fr lab) 6
    (fun a _ => by simp [sr2h2qcfzbKw]) kk hkk t ht
  have hl : (sr2h2qcfzbKw sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk])).length = 6 := by
    simp [sr2h2qcfzbKw]
  have h2 : (sr2h2qcfzbKw sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk]))[t]? =
      some ((sr2h2qcfzbKw sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk])).getD t 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [← sr2h2qcfzb_keyW_eq] at h1
  rw [h2] at h1
  rw [add_assoc]
  exact sr2h2qcfzb_seg_of_get hK h1

end Keys


section Prw

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_take_eq {α : Type _} (l : List α) (d : α) {i : ℕ} (hi : i ≤ l.length) :
    l.take i = (List.range i).map fun j => l.getD j d := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    simp at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem sr2h2qcfzb_prwB_len (i : ℕ) :
    (sr2h2qcfkPrwB E sub Fr lab i).length =
      3 * sr2h2qcfkNR E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)) := by
  unfold sr2h2qcfkPrwB sr2h2qcfkNR
  simp [List.length_flatMap, List.sum_const_nat, mul_comm]

theorem sr2h2qcfzb_rowOff_eq {i : ℕ} (hi : i ≤ (sr2h2qcfkTC E sub Fr lab).length) :
    ((((List.range (sr2h2qcfkTC E sub Fr lab).length).take i).map fun j =>
      (sr2h2qcfkPrwB E sub Fr lab j).length).sum) = 3 * sr2h2qcfkRowOff E sub Fr lab i := by
  unfold sr2h2qcfkRowOff
  rw [sr2h2qcfzb_take_eq (sr2h2qcfkTC E sub Fr lab) (0, 0) hi, List.take_range,
    min_eq_left hi]
  simp only [List.map_map, Function.comp_def, sr2h2qcfzb_prwB_len]
  rw [← List.sum_map_mul_left]

/-- Word `t < 3` of packed row `r` of block `i`. -/
theorem sr2h2qcfzb_prw_word {μ : ℕ → ℤ} {PRW : ℕ} (hP : SegN μ PRW (sr2h2qcfkPrwW E sub Fr lab))
    {i : ℕ} (hi : i < (sr2h2qcfkTC E sub Fr lab).length) {r : ℕ}
    (hr : r < sr2h2qcfkNR E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0))) {t : ℕ} (ht : t < 3) :
    μ (PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i + r) + t) =
      (((sr2h2qcfkPrwB E sub Fr lab i).getD (3 * r + t) 0 : ℕ) : ℤ) := by
  have hi' : i < (List.range (sr2h2qcfkTC E sub Fr lab).length).length := by simpa using hi
  have hm : 3 * r + t < ((sr2h2qcfkPrwB E sub Fr lab) ((List.range (sr2h2qcfkTC E sub Fr lab).length)[i])).length := by
    simp only [List.getElem_range]
    rw [sr2h2qcfzb_prwB_len]; omega
  have h1 := sr2h2qcfzb_flat_get (List.range (sr2h2qcfkTC E sub Fr lab).length)
    (sr2h2qcfkPrwB E sub Fr lab) i hi' (3 * r + t) hm
  rw [sr2h2qcfzb_rowOff_eq sub Fr lab hi.le] at h1
  simp only [List.getElem_range] at h1
  have h2 : 3 * sr2h2qcfkRowOff E sub Fr lab i + (3 * r + t) = 3 * (sr2h2qcfkRowOff E sub Fr lab i + r) + t := by ring
  rw [h2] at h1
  have h3 : (sr2h2qcfkPrwB E sub Fr lab i)[3 * r + t]? = some ((sr2h2qcfkPrwB E sub Fr lab i).getD (3 * r + t) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hm)]; rfl
  rw [h3] at h1
  rw [add_assoc]
  exact sr2h2qcfzb_seg_of_get hP h1

end Prw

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
`sr2h2qcfzkRo τ = Σ_{τ'<τ} |rows τ'|`; `sr2h2qcfzk_lt_eq` (the RO words of R's post are `sr2h2qcfzkRo`),
`sr2h2qcfzk_all_get` (row `i` of tuple `τ` is record `Ro τ + i` of RD).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzk_sum_ite (c : ℕ → ℕ) (τ : ℕ) : ∀ m : ℕ,
    ((List.range m).map fun τ' => if τ' < τ then c τ' else 0).sum = ∑ τ' ∈ Finset.range (min τ m), c τ' :=
  RamLib.lsum_ite_lt c τ

theorem sr2h2qcfzk_lsum (f : ℕ → ℕ) : ∀ m : ℕ, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i :=
  fun m => List.sum_map_range f m

section Rows

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- `Σ_{τ'<τ} |rows τ'|`: the first RD row of tuple `τ`. -/
noncomputable def sr2h2qcfzkRo (τ : ℕ) : ℕ := ∑ τ' ∈ Finset.range τ, (sr2hpcRows E sub Fr lab τ').length

theorem sr2h2qcfzk_lt_eq {τ : ℕ} (hτ : τ ≤ lab.nT) :
    sr2h2qcfrrLt ((sr2h2qcfzbAll E sub Fr lab).map fun r => r.getD 0 0) (τ : ℤ) = sr2h2qcfzkRo sub Fr lab τ := by
  unfold sr2h2qcfzbAll sr2h2qcfrrAll sr2h2qcfrrLt sr2h2qcfzkRo
  rw [List.map_flatMap, List.countP_flatMap]
  have : ∀ τ' ∈ List.range lab.nT, List.countP (fun t : ℤ => decide (t < (τ : ℤ)))
      (List.map (fun r : List ℤ => r.getD 0 0) (List.map (sr2h2qcfrrRec τ') (sr2hpcRows E sub Fr lab τ'))) =
      if τ' < τ then (sr2hpcRows E sub Fr lab τ').length else 0 := by
    intro τ' _
    have h : List.map (fun r : List ℤ => r.getD 0 0) (List.map (sr2h2qcfrrRec τ') (sr2hpcRows E sub Fr lab τ')) =
        List.replicate (sr2hpcRows E sub Fr lab τ').length (τ' : ℤ) := by
      apply List.ext_getElem <;> simp [sr2h2qcfrrRec]
    rw [h, List.countP_replicate]
    by_cases hl : τ' < τ
    · simp [hl]
    · simp [hl]
  have e : (List.map ((List.countP fun t => decide (t < (τ : ℤ))) ∘ fun a =>
        List.map (fun r : List ℤ => r.getD 0 0) (List.map (sr2h2qcfrrRec a) (sr2hpcRows E sub Fr lab a)))
        (List.range lab.nT)) = List.map (fun τ' => if τ' < τ then (sr2hpcRows E sub Fr lab τ').length else 0)
        (List.range lab.nT) := List.map_congr_left this
  rw [e, sr2h2qcfzk_sum_ite, min_eq_left hτ]

theorem sr2h2qcfzk_all_get {τ : ℕ} (hτ : τ < lab.nT) {i : ℕ} (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfzbAll E sub Fr lab).getD (sr2h2qcfzkRo sub Fr lab τ + i) [] =
      sr2h2qcfrrRec τ ((sr2hpcRows E sub Fr lab τ)[i]) := by
  have h := sr2h2qcfzb_flat_get (List.range lab.nT)
    (fun τ' => (sr2hpcRows E sub Fr lab τ').map (sr2h2qcfrrRec (n := E.x.n) (nSub := nSub) τ')) τ
    (by simpa using hτ) i (by simpa using hi)
  have e1 : (((List.range lab.nT).take τ).map fun a =>
      ((sr2hpcRows E sub Fr lab a).map (sr2h2qcfrrRec (n := E.x.n) (nSub := nSub) a)).length).sum =
      sr2h2qcfzkRo sub Fr lab τ := by
    rw [List.take_range, show min τ lab.nT = τ by omega]
    unfold sr2h2qcfzkRo
    rw [← sr2h2qcfzk_lsum]
    simp
  rw [e1] at h
  unfold sr2h2qcfzbAll sr2h2qcfrrAll
  simp only [List.getElem_range] at h
  rw [List.getD_eq_getElem?_getD, h]
  simp [List.getElem?_eq_getElem hi]

end Rows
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
# Part W bridges, the piece data `dd` of the geometry (`ModSr2Hub2PlanQCoreFRamZB5`)

Prefix `sr2h2qcfzb`. `sr2h2qcfzbDD LI kk` is the pure data of key `kk` of `sr2hp2cKeys`, computed from the geometry alone;
`LI` is the list of RD row indices of the layers (K's array `LAYI`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section DD

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The zero piece. -/
def sr2h2qcfzbDD0 : Sr2h2qcfw2PcData where
  τ := 0
  cc := 0
  rowLo := 0
  R := 0
  tail := 0
  N := 0
  f := 0
  ev := 0
  wRed := 0
  s := 0
  bC := 0
  c0 := 0
  c1 := 0
  s0 := 0
  s1 := 0
  cs := []
  xs := fun _ => 0
  rowv := fun _ => 0
  LS := fun _ => []
  lo := fun _ => 0

/-- Number of column records before tuple `τ` (`COFF τ`). -/
noncomputable def sr2h2qcfzbC0 (τ : ℕ) : ℕ :=
  ((List.range τ).map fun τ' => (sr2hpcCols E sub Fr lab τ').length).sum

/-- Number of slab records before tuple `τ` (`SOFF τ`). -/
noncomputable def sr2h2qcfzbS0 (τ : ℕ) : ℕ :=
  ((List.range τ).map fun τ' => (sr2hpcSlab E sub Fr lab τ').length).sum

/-- **The data of key `kk`.** -/
noncomputable def sr2h2qcfzbDD (LI : List ℕ) (kk : ℕ) : Sr2h2qcfw2PcData :=
  if h : kk < (sr2hp2cKeys E sub Fr lab).length then
    let k := (sr2hp2cKeys E sub Fr lab)[kk]
    let τ := k.1.val
    let par := sr2hpcParT E lab τ
    let rows := sr2hp2cRowsK E sub Fr lab τ k.2.2.1 k.2.2.2
    let blk := sr2hp2cRowPcs E sub Fr lab τ (k.2.2.2 / 2)
    let i0 := (sr2h2qcfkTC E sub Fr lab).idxOf (τ, k.2.2.2 / 2)
    let rl := k.2.2.1 * sr2hpcBR par
    let lo := fun r => sr2h2qcfkLayOff E sub Fr lab i0 + ((blk.take (rl + r)).map fun x => x.2.length).sum
    { τ := τ
      cc := k.2.2.2
      rowLo := sr2h2qcfkRowOff E sub Fr lab i0 + rl
      R := rows.length
      tail := if par.tail then 1 else 0
      N := par.N
      f := par.f.val
      ev := par.e
      wRed := par.wRed
      s := par.s
      bC := sr2hpcBC par
      c0 := sr2h2qcfzbC0 sub Fr lab τ
      c1 := sr2h2qcfzbC0 sub Fr lab τ + (sr2hpcCols E sub Fr lab τ).length
      s0 := sr2h2qcfzbS0 sub Fr lab τ
      s1 := sr2h2qcfzbS0 sub Fr lab τ + (sr2hpcSlab E sub Fr lab τ).length
      cs := (sr2hp2cColCh E sub Fr lab τ (k.2.2.2 / 2)).map Fin.val
      xs := fun u => (((sr2hpcSlab E sub Fr lab τ)[u]?).map Fin.val).getD 0
      rowv := fun r => ((rows[r]?).map fun x => x.1.val).getD 0
      LS := fun r => (List.range (((blk[rl + r]?).map fun x => x.2.length).getD 0)).map
        fun m => LI.getD (lo r + m) 0
      lo := lo }
  else sr2h2qcfzbDD0

theorem sr2h2qcfzbDD_of {LI : List ℕ} {kk : ℕ} (h : kk < (sr2hp2cKeys E sub Fr lab).length) :
    (sr2h2qcfzbDD sub Fr lab LI kk).τ = ((sr2hp2cKeys E sub Fr lab)[kk]).1.val ∧
    (sr2h2qcfzbDD sub Fr lab LI kk).cc = ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.2 ∧
    (sr2h2qcfzbDD sub Fr lab LI kk).R = (sr2hp2cRowsK E sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk]).1.val
      ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.1 ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.2).length ∧
    (sr2h2qcfzbDD sub Fr lab LI kk).rowLo =
      sr2h2qcfkRowOff E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).idxOf (((sr2hp2cKeys E sub Fr lab)[kk]).1.val,
        ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.2 / 2)) +
      ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.1 * sr2hpcBR (sr2hpcParT E lab ((sr2hp2cKeys E sub Fr lab)[kk]).1.val) := by
  unfold sr2h2qcfzbDD
  rw [dite_cond_eq_true (eq_true h)]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The four key facts of `Sr2h2qcfw2PcFacts` from K's `KEYS` segment. -/
theorem sr2h2qcfzb_keyFacts {μ : ℕ → ℤ} {KEYS : ℕ} (hK : SegN μ KEYS (sr2h2qcfkKeyW E sub Fr lab))
    {LI : List ℕ} {kk : ℕ} (h : kk < (sr2hp2cKeys E sub Fr lab).length) :
    μ (KEYS + 6 * kk) = (sr2h2qcfzbDD sub Fr lab LI kk).τ ∧
    μ (KEYS + 6 * kk + 3) = (sr2h2qcfzbDD sub Fr lab LI kk).cc ∧
    μ (KEYS + 6 * kk + 4) = (sr2h2qcfzbDD sub Fr lab LI kk).rowLo ∧
    μ (KEYS + 6 * kk + 5) = (sr2h2qcfzbDD sub Fr lab LI kk).R := by
  obtain ⟨e1, e2, e4, e3⟩ := sr2h2qcfzbDD_of sub Fr lab (LI := LI) h
  have w0 := sr2h2qcfzb_key_word sub Fr lab hK h (t := 0) (by norm_num)
  have w3 := sr2h2qcfzb_key_word sub Fr lab hK h (t := 3) (by norm_num)
  have w4 := sr2h2qcfzb_key_word sub Fr lab hK h (t := 4) (by norm_num)
  have w5 := sr2h2qcfzb_key_word sub Fr lab hK h (t := 5) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; simpa [sr2h2qcfzbKw] using w0
  · rw [e2]; simpa [sr2h2qcfzbKw] using w3
  · rw [e3]; simpa [sr2h2qcfzbKw] using w4
  · rw [e4]; simpa [sr2h2qcfzbKw] using w5

end DD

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
# Part W bridges, row and layer offsets (`ModSr2Hub2PlanQCoreFRamZB6`)

Prefix `sr2h2qcfzb`. Offsets of the blocks: `RowOff`, `LayOff` are monotone, additive, and a key's rows
`rowLo + r` and layers `lo r + m` lie below the totals `RowOff |TC|`, `LayOff |TC|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Off

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_sum_take_add {α : Type _} (l : List α) (f : α → ℕ) (i j : ℕ) :
    ((l.take (i + j)).map f).sum = ((l.take i).map f).sum + (((l.drop i).take j).map f).sum := by
  rw [List.take_add, List.map_append, List.sum_append]

theorem sr2h2qcfzb_rowOff_succ {i : ℕ} (hi : i < (sr2h2qcfkTC E sub Fr lab).length) :
    sr2h2qcfkRowOff E sub Fr lab (i + 1) = sr2h2qcfkRowOff E sub Fr lab i +
      sr2h2qcfkNR E sub Fr lab (sr2h2qcfkTC E sub Fr lab)[i] := by
  unfold sr2h2qcfkRowOff
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem sr2h2qcfzb_layOff_succ {i : ℕ} (hi : i < (sr2h2qcfkTC E sub Fr lab).length) :
    sr2h2qcfkLayOff E sub Fr lab (i + 1) = sr2h2qcfkLayOff E sub Fr lab i +
      sr2h2qcfkNL E sub Fr lab (sr2h2qcfkTC E sub Fr lab)[i] := by
  unfold sr2h2qcfkLayOff
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem sr2h2qcfzb_rowOff_mono {i j : ℕ} (h : i ≤ j) :
    sr2h2qcfkRowOff E sub Fr lab i ≤ sr2h2qcfkRowOff E sub Fr lab j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold sr2h2qcfkRowOff
  rw [sr2h2qcfzb_sum_take_add]; omega

theorem sr2h2qcfzb_layOff_mono {i j : ℕ} (h : i ≤ j) :
    sr2h2qcfkLayOff E sub Fr lab i ≤ sr2h2qcfkLayOff E sub Fr lab j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold sr2h2qcfkLayOff
  rw [sr2h2qcfzb_sum_take_add]; omega

/-- A block `(τ, c)` with `τ < nT`, `c < nCh` occurs in `TC`. -/
theorem sr2h2qcfzb_tc_mem {τ c : ℕ} (hτ : τ < lab.nT)
    (hc : c < sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))) :
    (τ, c) ∈ sr2h2qcfkTC E sub Fr lab := by
  unfold sr2h2qcfkTC
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨τ, hτ, c, hc, rfl, rfl⟩

/-- The index of a block: `TC[idxOf p] = p`. -/
theorem sr2h2qcfzb_tc_idx {p : ℕ × ℕ} (hp : p ∈ sr2h2qcfkTC E sub Fr lab) :
    (sr2h2qcfkTC E sub Fr lab).idxOf p < (sr2h2qcfkTC E sub Fr lab).length ∧
    (sr2h2qcfkTC E sub Fr lab).getD ((sr2h2qcfkTC E sub Fr lab).idxOf p) (0, 0) = p := by
  have h := List.idxOf_lt_length_of_mem hp
  refine ⟨h, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

end Off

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
# Part W bridges, the packed-row words (`ModSr2Hub2PlanQCoreFRamZB7`)

Prefix `sr2h2qcfzb`. The three words of the packed row `ρ` of the block `i` of `PRW` are
`(v, LayOff i + Σ_{ρ'<ρ} |layers ρ'|, |layers ρ|)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Prw3

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_prwB_words {i ρ : ℕ} (hρ : ρ < (sr2hp2cRowPcs E sub Fr lab
      ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).1 ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).2).length) :
    (sr2h2qcfkPrwB E sub Fr lab i).getD (3 * ρ) 0 =
      (((sr2hp2cRowPcs E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).1
        ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).2)[ρ]?.map fun x => x.1.val).getD 0) ∧
    (sr2h2qcfkPrwB E sub Fr lab i).getD (3 * ρ + 1) 0 =
      sr2h2qcfkLayOff E sub Fr lab i + (((sr2hp2cRowPcs E sub Fr lab
        ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).1 ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).2).take ρ).map
          fun x => x.2.length).sum ∧
    (sr2h2qcfkPrwB E sub Fr lab i).getD (3 * ρ + 2) 0 =
      (((sr2hp2cRowPcs E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).1
        ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).2)[ρ]?.map fun x => x.2.length).getD 0) := by
  unfold sr2h2qcfkPrwB
  simp only []
  generalize sr2hp2cRowPcs E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).1
    ((sr2h2qcfkTC E sub Fr lab).getD i (0, 0)).2 = rows at hρ ⊢
  generalize sr2h2qcfkLayOff E sub Fr lab i = lo
  have key : ∀ t, t < 3 → ((List.range rows.length).flatMap fun r =>
      [((rows[r]?.map fun x => x.1.val).getD 0),
       lo + ((rows.take r).map fun x => x.2.length).sum,
       ((rows[r]?.map fun x => x.2.length).getD 0)])[3 * ρ + t]? =
      ([((rows[ρ]?.map fun x => x.1.val).getD 0),
       lo + ((rows.take ρ).map fun x => x.2.length).sum,
       ((rows[ρ]?.map fun x => x.2.length).getD 0)])[t]? := by
    intro t ht
    have := sr2h2qcfzb_flat_fixed (List.range rows.length) (fun r =>
      [((rows[r]?.map fun x => x.1.val).getD 0),
       lo + ((rows.take r).map fun x => x.2.length).sum,
       ((rows[r]?.map fun x => x.2.length).getD 0)]) 3 (fun a _ => by simp) ρ (by simpa using hρ) t ht
    simpa using this
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD]; simpa using congrArg (fun o => o.getD 0) k0
  · rw [List.getD_eq_getElem?_getD]; simpa using congrArg (fun o => o.getD 0) k1
  · rw [List.getD_eq_getElem?_getD]; simpa using congrArg (fun o => o.getD 0) k2

end Prw3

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
# Part W bridges, rows and layers of a key (`ModSr2Hub2PlanQCoreFRamZB8`)

Prefix `sr2h2qcfzb`. From the posts of K (`PRW` segment, `LAYI` segment) the row/layer words of every key `kk` and row `r < R`:
`hrowv`, `hlo`, `hcn`, `hlay` of `Sr2h2qcfw2RowsH`, and the totals `rowLo + R ≤ RowOff |TC|`, `lo r + cnt r ≤ LayOff |TC|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rows

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_key_mem {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk : k ∈ sr2hp2cKeys E sub Fr lab) :
    k.1.val < lab.nT ∧
    k.2.2.2 < 2 * sr2hpcNCh (sr2hpcCols E sub Fr lab k.1.val) (sr2hpcBC (sr2hpcParT E lab k.1.val)) ∧
    k.2.2.1 < sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab k.1.val (k.2.2.2 / 2))
      (sr2hpcBR (sr2hpcParT E lab k.1.val)) := by
  unfold sr2hp2cKeys at hk
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, List.mem_finRange, true_and,
    Option.map_eq_some_iff] at hk
  obtain ⟨τ, cc, hcc, cr, hcr, b, hb, rfl⟩ := hk
  exact ⟨τ.isLt, hcc, hcr⟩

/-- The block of a key. -/
theorem sr2h2qcfzb_blk {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ} (hk : k ∈ sr2hp2cKeys E sub Fr lab) :
    (sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2) < (sr2h2qcfkTC E sub Fr lab).length ∧
    (sr2h2qcfkTC E sub Fr lab).getD ((sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2)) (0, 0) =
      (k.1.val, k.2.2.2 / 2) ∧
    k.2.2.1 * sr2hpcBR (sr2hpcParT E lab k.1.val) <
      (sr2hp2cRowPcs E sub Fr lab k.1.val (k.2.2.2 / 2)).length := by
  obtain ⟨h1, h2, h3⟩ := sr2h2qcfzb_key_mem sub Fr lab hk
  have hmem : (k.1.val, k.2.2.2 / 2) ∈ sr2h2qcfkTC E sub Fr lab :=
    sr2h2qcfzb_tc_mem sub Fr lab h1 (by omega)
  obtain ⟨a, b⟩ := sr2h2qcfzb_tc_idx sub Fr lab hmem
  refine ⟨a, b, ?_⟩
  have hBR := sr2hpc_BR_pos (sr2hpcParT E lab k.1.val)
  unfold sr2hpcNCh at h3
  by_contra hc
  have h5 : ((sr2hp2cRowPcs E sub Fr lab k.1.val (k.2.2.2 / 2)).length + sr2hpcBR (sr2hpcParT E lab k.1.val) - 1) /
      sr2hpcBR (sr2hpcParT E lab k.1.val) ≤ k.2.2.1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hBR]
    have := Nat.mul_comm (sr2hpcBR (sr2hpcParT E lab k.1.val)) k.2.2.1
    omega
  omega

end Rows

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
# Part W bridges, the row facts of a key (`ModSr2Hub2PlanQCoreFRamZB9`)

Prefix `sr2h2qcfzb`. `sr2h2qcfzb_rowFacts`: `hrowv`, `hlo`, `hcn`, `hlay` and the totals for every key and row.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section RowFacts

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfzb_rows_get {α : Type _} (l : List α) (b c r : ℕ) (hr : r < (sr2hpcCh l b c).length) :
    (sr2hpcCh l b c)[r]? = l[c * b + r]? ∧ c * b + r < l.length := by
  unfold sr2hpcCh at hr ⊢
  simp only [List.length_take, List.length_drop] at hr
  refine ⟨?_, by omega⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]

set_option maxHeartbeats 1600000 in
theorem sr2h2qcfzb_rowFacts {μ : ℕ → ℤ} {PRW LAYI : ℕ} {LI : List ℕ}
    (hP : SegN μ PRW (sr2h2qcfkPrwW E sub Fr lab)) (hL : SegN μ LAYI LI)
    (hLI : LI.length = sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length)
    {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) {r : ℕ}
    (hr : r < (sr2h2qcfzbDD sub Fr lab LI kk).R) :
    μ (PRW + 3 * ((sr2h2qcfzbDD sub Fr lab LI kk).rowLo + r)) = (sr2h2qcfzbDD sub Fr lab LI kk).rowv r ∧
    μ (PRW + 3 * (sr2h2qcfzbDD sub Fr lab LI kk).rowLo + 3 * r + 1) = (sr2h2qcfzbDD sub Fr lab LI kk).lo r ∧
    μ (PRW + 3 * (sr2h2qcfzbDD sub Fr lab LI kk).rowLo + 3 * r + 2) =
      ((sr2h2qcfzbDD sub Fr lab LI kk).LS r).length ∧
    (∀ m < ((sr2h2qcfzbDD sub Fr lab LI kk).LS r).length,
      μ (LAYI + (sr2h2qcfzbDD sub Fr lab LI kk).lo r + m) =
        (((sr2h2qcfzbDD sub Fr lab LI kk).LS r).getD m 0 : ℕ)) ∧
    (sr2h2qcfzbDD sub Fr lab LI kk).rowLo + (sr2h2qcfzbDD sub Fr lab LI kk).R ≤
      sr2h2qcfkRowOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length ∧
    (sr2h2qcfzbDD sub Fr lab LI kk).lo r + ((sr2h2qcfzbDD sub Fr lab LI kk).LS r).length ≤
      sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length := by
  have hk := List.getElem_mem hkk
  obtain ⟨hi0, hgd, hrl⟩ := sr2h2qcfzb_blk sub Fr lab hk
  generalize hKK : (sr2hp2cKeys E sub Fr lab)[kk] = k at hk hi0 hgd hrl
  unfold sr2h2qcfzbDD at hr ⊢
  rw [dif_pos hkk, hKK] at hr ⊢
  simp only [] at hr ⊢
  generalize hi : (sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2) = i0 at hi0 hgd hr ⊢
  generalize hblk : sr2hp2cRowPcs E sub Fr lab k.1.val (k.2.2.2 / 2) = blk at hrl hr ⊢
  have hRK : sr2hp2cRowsK E sub Fr lab (↑k.1) k.2.2.1 k.2.2.2 =
      sr2hpcCh blk (sr2hpcBR (sr2hpcParT E lab ↑k.1)) k.2.2.1 := by
    unfold sr2hp2cRowsK; rw [hblk]
  have hNR : sr2h2qcfkNR E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0)) = blk.length := by
    unfold sr2h2qcfkNR; rw [hgd]; simp [hblk]
  have hNL : sr2h2qcfkNL E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0)) =
      (blk.map fun x => x.2.length).sum := by
    unfold sr2h2qcfkNL; rw [hgd]; simp [hblk]
  rw [hRK] at hr ⊢
  obtain ⟨hget, hlt⟩ := sr2h2qcfzb_rows_get blk _ k.2.2.1 r hr
  generalize hrl' : k.2.2.1 * sr2hpcBR (sr2hpcParT E lab ↑k.1) = rl at hrl hget hlt
  have hlen : (sr2hpcCh blk (sr2hpcBR (sr2hpcParT E lab ↑k.1)) k.2.2.1).length ≤ blk.length - rl := by
    unfold sr2hpcCh; simp only [List.length_take, List.length_drop]
    rw [hrl']; omega
  have hρ : rl + r < blk.length := by omega
  have hTC : i0 < (sr2h2qcfkTC E sub Fr lab).length := hi0
  have hROs := sr2h2qcfzb_rowOff_succ sub Fr lab hTC
  have hLOs := sr2h2qcfzb_layOff_succ sub Fr lab hTC
  have hgetI : (sr2h2qcfkTC E sub Fr lab)[i0] = (sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0]; rfl
  rw [hgetI, hNR] at hROs
  rw [hgetI, hNL] at hLOs
  have hROm := sr2h2qcfzb_rowOff_mono sub Fr lab (i := i0 + 1) (j := (sr2h2qcfkTC E sub Fr lab).length) hi0
  have hLOm := sr2h2qcfzb_layOff_mono sub Fr lab (i := i0 + 1) (j := (sr2h2qcfkTC E sub Fr lab).length) hi0
  have hhd : ((blk.take (rl + r)).map (fun x => x.2.length)).sum + (blk[rl + r]).2.length ≤
      (blk.map fun x => x.2.length).sum := by
    have e : blk = blk.take (rl + r) ++ (blk[rl + r] :: blk.drop (rl + r + 1)) := by
      rw [← List.drop_eq_getElem_cons hρ, List.take_append_drop]
    conv_rhs => rw [e]
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  have hcnt : ((blk[rl + r]?).map fun x => x.2.length).getD 0 = (blk[rl + r]).2.length := by
    rw [List.getElem?_eq_getElem hρ]; rfl
  rw [hget]
  have hrB : rl + r < sr2h2qcfkNR E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0)) := by
    rw [hNR]; exact hρ
  have W0 := sr2h2qcfzb_prw_word sub Fr lab hP hi0 hrB (t := 0) (by norm_num)
  have W1 := sr2h2qcfzb_prw_word sub Fr lab hP hi0 hrB (t := 1) (by norm_num)
  have W2 := sr2h2qcfzb_prw_word sub Fr lab hP hi0 hrB (t := 2) (by norm_num)
  have hρ' : rl + r < (sr2hp2cRowPcs E sub Fr lab ((sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0)).1
      ((sr2h2qcfkTC E sub Fr lab).getD i0 (0, 0)).2).length := by
    rw [hgd]; simp only []; rw [hblk]; exact hρ
  obtain ⟨V0, V1, V2⟩ := sr2h2qcfzb_prwB_words sub Fr lab (i := i0) hρ'
  rw [hgd] at V0 V1 V2
  simp only [hblk] at V0 V1 V2
  simp only [Nat.add_zero] at W0
  rw [V0] at W0; rw [V1] at W1; rw [V2] at W2
  simp only [List.length_map, List.length_range, hcnt]
  have e1 : PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + (rl + r)) =
      PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + rl + r) := by ring
  have e2 : PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + (rl + r)) + 1 =
      PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + rl) + 3 * r + 1 := by ring
  have e3 : PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + (rl + r)) + 2 =
      PRW + 3 * (sr2h2qcfkRowOff E sub Fr lab i0 + rl) + 3 * r + 2 := by ring
  rw [e1] at W0; rw [e2] at W1; rw [e3] at W2
  rw [hcnt] at W2
  refine ⟨W0, W1, W2, ?_, by omega, by omega⟩
  intro m hm
  have hglt : sr2h2qcfkLayOff E sub Fr lab i0 + ((blk.take (rl + r)).map fun x => x.2.length).sum + m <
      LI.length := by omega
  rw [add_assoc LAYI, hL.read hglt]
  simp [List.getD_eq_getElem?_getD, hm]

end RowFacts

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
# Part W bridges, the column and slab facts of a key (`ModSr2Hub2PlanQCoreFRamZB10`)

Prefix `sr2h2qcfzb`. `Sr2h2qcfzbCP` bundles the memory facts delivered by parts P and C (parameters `PAR`, offsets `COFF/SOFF`, the sorted
column list `CW` and slab list `SW`, in the form of their word lists). `sr2h2qcfzb_cpFacts` derives from it the fields of
`Sr2h2qcfw2PcFacts` that concern `PAR`, `COFF`, `SOFF`, `CW`, `SW`, `PRT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section CP

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Memory facts of P and C (word level): parameters, offsets, columns and slab reads of every tuple. -/
structure Sr2h2qcfzbCP (μ : ℕ → ℤ) (PAR COFF CW SW SOFF PRT : ℕ) : Prop where
  par0 : ∀ τ < lab.nT, μ (PAR + 10 * τ) = (((if (sr2hpcParT E lab τ).tail then 1 else 0 : ℕ)) : ℤ)
  par1 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 1) = (sr2hpcParT E lab τ).N
  par2 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 2) = ((sr2hpcParT E lab τ).f.val : ℕ)
  par3 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 3) = (sr2hpcParT E lab τ).e
  par4 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 4) = (sr2hpcParT E lab τ).wRed
  par5 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 5) = (sr2hpcParT E lab τ).s
  par7 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 7) = sr2hpcBC (sr2hpcParT E lab τ)
  coff : ∀ τ ≤ lab.nT, μ (COFF + τ) = sr2h2qcfzbC0 sub Fr lab τ
  soff : ∀ τ ≤ lab.nT, μ (SOFF + τ) = sr2h2qcfzbS0 sub Fr lab τ
  cw : ∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcCols E sub Fr lab τ).length),
    μ (CW + 6 * (sr2h2qcfzbC0 sub Fr lab τ + u) + 1) = ((sr2hpcCols E sub Fr lab τ)[u]).val
  sw : ∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcSlab E sub Fr lab τ).length),
    μ (SW + 6 * (sr2h2qcfzbS0 sub Fr lab τ + u) + 1) = ((sr2hpcSlab E sub Fr lab τ)[u]).val
  prt : ∀ i < E.x.n, μ (PRT + i) = ((i % 2 : ℕ) : ℤ)

theorem sr2h2qcfzb_C0_succ (τ : ℕ) :
    sr2h2qcfzbC0 sub Fr lab (τ + 1) = sr2h2qcfzbC0 sub Fr lab τ + (sr2hpcCols E sub Fr lab τ).length := by
  unfold sr2h2qcfzbC0; rw [List.range_succ]; simp

theorem sr2h2qcfzb_S0_succ (τ : ℕ) :
    sr2h2qcfzbS0 sub Fr lab (τ + 1) = sr2h2qcfzbS0 sub Fr lab τ + (sr2hpcSlab E sub Fr lab τ).length := by
  unfold sr2h2qcfzbS0; rw [List.range_succ]; simp

/-- The column chunk of a key has `min bC (len - c bC)` names, starting at `c * bC`. -/
theorem sr2h2qcfzb_colCh_len (τ c : ℕ) :
    (sr2hp2cColCh E sub Fr lab τ c).length =
      min (sr2hpcBC (sr2hpcParT E lab τ)) ((sr2hpcCols E sub Fr lab τ).length - c * sr2hpcBC (sr2hpcParT E lab τ)) := by
  unfold sr2hp2cColCh sr2hpcCh
  simp only [List.length_take, List.length_drop]

theorem sr2h2qcfzb_colCh_get (τ c u : ℕ) (hu : u < (sr2hp2cColCh E sub Fr lab τ c).length) :
    (sr2hp2cColCh E sub Fr lab τ c)[u]? =
      (sr2hpcCols E sub Fr lab τ)[c * sr2hpcBC (sr2hpcParT E lab τ) + u]? := by
  obtain ⟨h, -⟩ := sr2h2qcfzb_rows_get (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) c u hu
  exact h

theorem sr2h2qcfzb_cols_nodup (τ : ℕ) : ((sr2hpcCols E sub Fr lab τ).map Fin.val).Nodup :=
  (sr2h2qcfc_cols_sorted E sub Fr lab τ).imp ne_of_lt

theorem sr2h2qcfzb_colCh_nodup (τ c : ℕ) : ((sr2hp2cColCh E sub Fr lab τ c).map Fin.val).Nodup := by
  have hs : (sr2hp2cColCh E sub Fr lab τ c).Sublist (sr2hpcCols E sub Fr lab τ) := by
    unfold sr2hp2cColCh sr2hpcCh
    exact (List.take_sublist _ _).trans (List.drop_sublist _ _)
  exact (sr2h2qcfzb_cols_nodup sub Fr lab τ).sublist (hs.map _)



set_option maxHeartbeats 3200000 in
/-- The `PAR/COFF/SOFF/CW/SW/PRT` fields of `Sr2h2qcfw2PcFacts` of key `kk`. -/
theorem sr2h2qcfzb_cpFacts {μ : ℕ → ℤ} {PAR COFF CW SW SOFF PRT : ℕ} (H : Sr2h2qcfzbCP sub Fr lab μ PAR COFF CW SW SOFF PRT)
    {LI : List ℕ} {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) {space : ℕ} (hn : E.x.n ≤ space) :
    let d := sr2h2qcfzbDD sub Fr lab LI kk
    μ (PAR + 10 * d.τ) = d.tail ∧ μ (PAR + 10 * d.τ + 1) = d.N ∧ μ (PAR + 10 * d.τ + 2) = d.f ∧
    μ (PAR + 10 * d.τ + 3) = d.ev ∧ μ (PAR + 10 * d.τ + 4) = d.wRed ∧ μ (PAR + 10 * d.τ + 5) = d.s ∧
    μ (PAR + 10 * d.τ + 7) = d.bC ∧ μ (COFF + d.τ) = d.c0 ∧ μ (COFF + d.τ + 1) = d.c1 ∧
    μ (SOFF + d.τ) = d.s0 ∧ μ (SOFF + d.τ + 1) = d.s1 ∧ d.c0 ≤ d.c1 ∧ d.st ≤ d.c1 - d.c0 ∧ d.s0 ≤ d.s1 ∧
    d.J = min d.bC (d.c1 - d.c0 - d.st) ∧
    (∀ u < d.J, μ (CW + 6 * (d.c0 + d.st + u) + 1) = d.cs.getD u 0) ∧ d.cs.Nodup ∧
    (∀ j ∈ d.cs, j < E.x.n) ∧ (∀ u < d.sCnt, μ (SW + 6 * (d.s0 + u) + 1) = d.xs u) ∧
    (∀ u < d.sCnt, μ (PRT + d.xs u) = ((d.xs u % 2 : ℕ) : ℤ)) ∧ (∀ u < d.sCnt, d.xs u ≤ space) := by
  intro d
  have hk := List.getElem_mem hkk
  obtain ⟨hτ, hcc, -⟩ := sr2h2qcfzb_key_mem sub Fr lab hk
  generalize hKK : (sr2hp2cKeys E sub Fr lab)[kk] = k at hk hτ hcc
  have hd : d = (sr2h2qcfzbDD sub Fr lab LI kk) := rfl
  have hDD : d.τ = k.1.val ∧ d.cc = k.2.2.2 ∧ d.bC = sr2hpcBC (sr2hpcParT E lab k.1.val) ∧
      d.c0 = sr2h2qcfzbC0 sub Fr lab k.1.val ∧
      d.c1 = sr2h2qcfzbC0 sub Fr lab k.1.val + (sr2hpcCols E sub Fr lab k.1.val).length ∧
      d.s0 = sr2h2qcfzbS0 sub Fr lab k.1.val ∧
      d.s1 = sr2h2qcfzbS0 sub Fr lab k.1.val + (sr2hpcSlab E sub Fr lab k.1.val).length ∧
      d.cs = (sr2hp2cColCh E sub Fr lab k.1.val (k.2.2.2 / 2)).map Fin.val ∧
      (∀ u, d.xs u = (((sr2hpcSlab E sub Fr lab k.1.val)[u]?).map Fin.val).getD 0) ∧
      d.tail = (if (sr2hpcParT E lab k.1.val).tail then 1 else 0) ∧
      d.N = (sr2hpcParT E lab k.1.val).N ∧ d.f = (sr2hpcParT E lab k.1.val).f.val ∧
      d.ev = (sr2hpcParT E lab k.1.val).e ∧ d.wRed = (sr2hpcParT E lab k.1.val).wRed ∧
      d.s = (sr2hpcParT E lab k.1.val).s := by
    rw [hd]; unfold sr2h2qcfzbDD; rw [dif_pos hkk, hKK]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hDD
  have hcolsLen := sr2h2qcfzb_cols_len (E := E) (sub := sub) (Fr := Fr) (lab := lab) k.1.val
  have hBC := sr2hpc_BC_pos (sr2hpcParT E lab k.1.val)
  have hst : d.st = (k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val) := by
    show (d.cc / 2) * d.bC = _; rw [e2, e3]
  have hlt : (k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val) < (sr2hpcCols E sub Fr lab k.1.val).length := by
    unfold sr2hpcNCh at hcc
    by_contra hc
    have h5 : ((sr2hpcCols E sub Fr lab k.1.val).length + sr2hpcBC (sr2hpcParT E lab k.1.val) - 1) /
        sr2hpcBC (sr2hpcParT E lab k.1.val) ≤ k.2.2.2 / 2 := by
      rw [Nat.div_le_iff_le_mul_add_pred hBC]
      have := Nat.mul_comm (sr2hpcBC (sr2hpcParT E lab k.1.val)) (k.2.2.2 / 2)
      omega
    omega
  have hc1 : sr2h2qcfzbC0 sub Fr lab (k.1.val + 1) = d.c1 := by rw [sr2h2qcfzb_C0_succ, e5]
  have hs1 : sr2h2qcfzbS0 sub Fr lab (k.1.val + 1) = d.s1 := by rw [sr2h2qcfzb_S0_succ, e7]
  have hJ : d.J = min d.bC (d.c1 - d.c0 - d.st) := by
    show d.cs.length = _
    rw [e8, List.length_map, sr2h2qcfzb_colCh_len, e3, e4, e5, hst]
    congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e10]; exact H.par0 _ hτ
  · rw [e1, e11]; exact H.par1 _ hτ
  · rw [e1, e12]; exact H.par2 _ hτ
  · rw [e1, e13]; exact H.par3 _ hτ
  · rw [e1, e14]; exact H.par4 _ hτ
  · rw [e1, e15]; exact H.par5 _ hτ
  · rw [e1, e3]; exact H.par7 _ hτ
  · rw [e1, e4]; exact H.coff _ hτ.le
  · rw [e1, ← hc1]; exact H.coff _ hτ
  · rw [e1, e6]; exact H.soff _ hτ.le
  · rw [e1, ← hs1]; exact H.soff _ hτ
  · rw [e4, e5]; omega
  · rw [e4, e5, hst]; omega
  · rw [e6, e7]; omega
  · intro u hu
    have hu' : u < (sr2hp2cColCh E sub Fr lab k.1.val (k.2.2.2 / 2)).length := by
      have : d.J = (sr2hp2cColCh E sub Fr lab k.1.val (k.2.2.2 / 2)).length := by
        show d.cs.length = _; rw [e8, List.length_map]
      omega
    have hg := sr2h2qcfzb_colCh_get sub Fr lab k.1.val (k.2.2.2 / 2) u hu'
    have hlen : (k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val) + u < (sr2hpcCols E sub Fr lab k.1.val).length := by
      have := sr2h2qcfzb_colCh_len sub Fr lab k.1.val (k.2.2.2 / 2)
      omega
    have hcw := H.cw k.1.val hτ _ hlen
    have hgd : d.cs.getD u 0 = ((sr2hpcCols E sub Fr lab k.1.val)[(k.2.2.2 / 2) * sr2hpcBC (sr2hpcParT E lab k.1.val) + u]'hlen).val := by
      rw [e8, List.getD_eq_getElem?_getD, List.getElem?_map, hg, List.getElem?_eq_getElem hlen]; rfl
    rw [e4, hst, hgd, ← hcw]
    congr 2; ring
  · rw [e8]; exact sr2h2qcfzb_colCh_nodup sub Fr lab _ _
  · intro j hj
    rw [e8] at hj
    obtain ⟨jf, -, rfl⟩ := List.mem_map.1 hj
    exact jf.isLt
  · intro u hu
    have hsC : d.sCnt = (sr2hpcSlab E sub Fr lab k.1.val).length := by
      show d.s1 - d.s0 = _; rw [e6, e7]; omega
    have hu' : u < (sr2hpcSlab E sub Fr lab k.1.val).length := by omega
    have hxs : d.xs u = ((sr2hpcSlab E sub Fr lab k.1.val)[u]'hu').val := by
      rw [e9, List.getElem?_eq_getElem hu']; rfl
    rw [e6, hxs]; exact H.sw k.1.val hτ u hu'
  · intro u hu
    have hsC : d.sCnt = (sr2hpcSlab E sub Fr lab k.1.val).length := by
      show d.s1 - d.s0 = _; rw [e6, e7]; omega
    have hu' : u < (sr2hpcSlab E sub Fr lab k.1.val).length := by omega
    have hxs : d.xs u = ((sr2hpcSlab E sub Fr lab k.1.val)[u]'hu').val := by
      rw [e9, List.getElem?_eq_getElem hu']; rfl
    rw [hxs]; exact H.prt _ ((sr2hpcSlab E sub Fr lab k.1.val)[u]'hu').isLt
  · intro u hu
    have hsC : d.sCnt = (sr2hpcSlab E sub Fr lab k.1.val).length := by
      show d.s1 - d.s0 = _; rw [e6, e7]; omega
    have hu' : u < (sr2hpcSlab E sub Fr lab k.1.val).length := by omega
    have hxs : d.xs u = ((sr2hpcSlab E sub Fr lab k.1.val)[u]'hu').val := by
      rw [e9, List.getElem?_eq_getElem hu']; rfl
    have := ((sr2hpcSlab E sub Fr lab k.1.val)[u]'hu').isLt
    omega

end CP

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
# Part W bridges, the layer list and the link `hLS` (`ModSr2Hub2PlanQCoreFRamZB11`)

Prefix `sr2h2qcfzb`. `sr2h2qcfzbLayL` is the list of all layers in `LAY` order (the list behind `sr2h2qcfkLayW`). `sr2h2qcfzb_layL_get`:
the layer `m` of packed row `ρ` of block `i` sits at `LayOff i + Σ_{ρ'<ρ} |layers ρ'| + m`. `sr2h2qcfzb_LS_eq`: with a decoder `decode` that
reads `LAYI` entries back as layers (`hdec`), the layers of row `r` of key `kk`, decoded, are exactly `(RowsK)[r].2` (hence a Perm of `pcLay`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section LayL

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- All layers, in `LAY` order. -/
noncomputable def sr2h2qcfzbLayL : List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  (sr2h2qcfkTC E sub Fr lab).flatMap fun p =>
    (sr2hp2cRowPcs E sub Fr lab p.1 p.2).flatMap fun r => r.2

theorem sr2h2qcfzb_layL_get {i : ℕ} (hi : i < (sr2h2qcfkTC E sub Fr lab).length) {p : ℕ × ℕ}
    (hp : (sr2h2qcfkTC E sub Fr lab)[i] = p) {blk : List (Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)))}
    (hblk : sr2hp2cRowPcs E sub Fr lab p.1 p.2 = blk) {ρ m : ℕ}
    (hρ : ρ < blk.length) (hm : m < (blk[ρ]).2.length) :
    (sr2h2qcfzbLayL sub Fr lab)[sr2h2qcfkLayOff E sub Fr lab i +
      ((blk.take ρ).map fun x => x.2.length).sum + m]? = ((blk[ρ]).2)[m]? := by
  subst hp
  have hlen : ∀ p, ((sr2hp2cRowPcs E sub Fr lab p.1 p.2).flatMap fun r => r.2).length =
      sr2h2qcfkNL E sub Fr lab p := by
    intro p; unfold sr2h2qcfkNL; simp [List.length_flatMap]
  have h2 := sr2h2qcfzb_flat_get blk (fun r => r.2) ρ hρ m hm
  have hm2 : ((blk.take ρ).map fun x => x.2.length).sum + m <
      ((((sr2h2qcfkTC E sub Fr lab)[i]) |> fun p => (sr2hp2cRowPcs E sub Fr lab p.1 p.2).flatMap fun r => r.2)).length := by
    rw [hlen, sr2h2qcfkNL, hblk]
    have : ((blk.take ρ).map fun x => x.2.length).sum + (blk[ρ]).2.length ≤ (blk.map fun x => x.2.length).sum := by
      have e : blk = blk.take ρ ++ (blk[ρ] :: blk.drop (ρ + 1)) := by
        rw [← List.drop_eq_getElem_cons hρ, List.take_append_drop]
      conv_rhs => rw [e]
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      omega
    omega
  have h1 := sr2h2qcfzb_flat_get (sr2h2qcfkTC E sub Fr lab) (fun p =>
    (sr2hp2cRowPcs E sub Fr lab p.1 p.2).flatMap fun r => r.2) i hi
    (((blk.take ρ).map fun x => x.2.length).sum + m) hm2
  have hoff : (((sr2h2qcfkTC E sub Fr lab).take i).map fun a =>
      ((sr2hp2cRowPcs E sub Fr lab a.1 a.2).flatMap fun r => r.2).length).sum =
      sr2h2qcfkLayOff E sub Fr lab i := by
    unfold sr2h2qcfkLayOff
    congr 1
    refine List.map_congr_left fun a _ => hlen a
  rw [hoff] at h1
  unfold sr2h2qcfzbLayL
  rw [← add_assoc] at h1
  rw [h1]
  rw [hblk]
  rw [h2]



set_option maxHeartbeats 1600000 in
/-- **The link `hLS`**: the decoded layers of row `r` of key `kk` are exactly the layers of the packed row `(RowsK kk)[r]`. -/
theorem sr2h2qcfzb_LS_eq {LI : List ℕ} {decode : ℕ → (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hdec : ∀ g (hg : g < (sr2h2qcfzbLayL sub Fr lab).length),
      decode (LI.getD g 0) = (sr2h2qcfzbLayL sub Fr lab)[g])
    {kk : ℕ} (hkk : kk < (sr2hp2cKeys E sub Fr lab).length) {r : ℕ}
    (hr : r < (sr2h2qcfzbDD sub Fr lab LI kk).R) :
    ∃ h : r < (sr2hp2cRowsK E sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk]).1.val
        ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.1 ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.2).length,
      ((sr2h2qcfzbDD sub Fr lab LI kk).LS r).map decode =
        ((sr2hp2cRowsK E sub Fr lab ((sr2hp2cKeys E sub Fr lab)[kk]).1.val
          ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.1 ((sr2hp2cKeys E sub Fr lab)[kk]).2.2.2)[r]).2 := by
  have hk := List.getElem_mem hkk
  obtain ⟨hi0, hgd, hrl⟩ := sr2h2qcfzb_blk sub Fr lab hk
  generalize hKK : (sr2hp2cKeys E sub Fr lab)[kk] = k at hk hi0 hgd hrl
  unfold sr2h2qcfzbDD at hr ⊢
  rw [dif_pos hkk, hKK] at hr ⊢
  simp only [] at hr ⊢
  generalize hi : (sr2h2qcfkTC E sub Fr lab).idxOf (k.1.val, k.2.2.2 / 2) = i0 at hi0 hgd hr ⊢
  generalize hblk : sr2hp2cRowPcs E sub Fr lab k.1.val (k.2.2.2 / 2) = blk at hrl hr ⊢
  have hRK : sr2hp2cRowsK E sub Fr lab (↑k.1) k.2.2.1 k.2.2.2 =
      sr2hpcCh blk (sr2hpcBR (sr2hpcParT E lab ↑k.1)) k.2.2.1 := by
    unfold sr2hp2cRowsK; rw [hblk]
  rw [hRK] at hr ⊢
  obtain ⟨hget, hlt⟩ := sr2h2qcfzb_rows_get blk _ k.2.2.1 r hr
  refine ⟨hr, ?_⟩
  generalize hrl' : k.2.2.1 * sr2hpcBR (sr2hpcParT E lab ↑k.1) = rl at hrl hget hlt
  have hρ : rl + r < blk.length := by omega
  have hrow : (sr2hpcCh blk (sr2hpcBR (sr2hpcParT E lab ↑k.1)) k.2.2.1)[r] = blk[rl + r] := by
    have := hget
    rw [List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hρ] at this
    simpa using this
  rw [hrow]
  have hgetI : (sr2h2qcfkTC E sub Fr lab)[i0] = (↑k.1, k.2.2.2 / 2) := by
    rw [← hgd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0]; rfl
  have hcnt : ((blk[rl + r]?).map fun x => x.2.length).getD 0 = (blk[rl + r]).2.length := by
    rw [List.getElem?_eq_getElem hρ]; rfl
  rw [hcnt]
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hm : m < (blk[rl + r]).2.length := by simpa using h1
    have hL := sr2h2qcfzb_layL_get sub Fr lab (i := i0) hi0 (p := (↑k.1, k.2.2.2 / 2)) hgetI hblk
      (ρ := rl + r) (m := m) hρ hm
    obtain ⟨hlt', hx⟩ := List.getElem?_eq_some_iff.1 (hL.trans (List.getElem?_eq_getElem hm))
    have := hdec _ hlt'
    rw [hx] at this
    simpa [List.getD_eq_getElem?_getD] using this

end LayL

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcfzb`. `sr2h2qcfzb_par_le`: every parameter word of every tuple is `≤ n` for `n ≥ max (2^100) (4M)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_log4 {n : ℕ} (hn : 16 ≤ n) : 4 * Nat.log2 n ≤ n := by
  have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h2 : 4 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).2 hn
  have key : ∀ L, 4 ≤ L → 4 * L ≤ 2 ^ L := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => norm_num
    | succ L hL ih => rw [pow_succ]; omega
  exact le_trans (key _ h2) h1

theorem sr2h2qcfzb_par_le {E : Sr2PlanEnv} {M : ℕ} (hM : 10 ^ 98 ≤ M) (S : Sr2hpySel E sr2hrdD.rg M)
    (hn : 2 ^ 100 ≤ E.x.n) (hnM : 4 * M ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n) (τ : ℕ) :
    (sr2hpcParT E S.dat.lab τ).N ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).e ≤ E.x.n ∧
    (sr2hpcParT E S.dat.lab τ).wRed ≤ E.x.n ∧ (sr2hpcParT E S.dat.lab τ).s ≤ E.x.n ∧
    ((sr2hpcParT E S.dat.lab τ).f.val ≤ E.x.n) := by
  have h16 : 16 ≤ E.x.n := le_trans (by norm_num) hn
  have hl4 := sr2h2qcfzb_log4 h16
  have hw := sr2h2qp_w_le (by omega) hqw
  have hlen := sr2h2qpm_sig_len S τ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) ≤ E.x.n
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))
  · show (S.dat.lab.sig τ).sum ≤ E.x.n
    obtain ⟨x, hx⟩ : ∃ x, S.dat.lab.sig τ = [x] := by
      match h : S.dat.lab.sig τ, hlen with
      | [x], _ => exact ⟨x, rfl⟩
    rw [hx]
    have hx1 : x ≤ sr2hplNB M E.x.n * M := sr2h2qpd_sig_le S τ x (by rw [hx]; simp)
    have hb := sr2hpl_nB_M_le (M := M) (by omega) E.x.n
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have : x ≤ M * sr2hplNB M E.x.n := by rw [Nat.mul_comm]; exact hx1
    generalize M * sr2hplNB M E.x.n = X at this hb
    norm_num at hb
    omega
  · have : (sr2hpcParT E S.dat.lab τ).wRed ≤ E.w := (sr2hpc_par_W E _).1
    omega
  · have : (sr2hpcParT E S.dat.lab τ).s = 1 := rfl
    omega
  · have := (sr2hpcParT E S.dat.lab τ).f.isLt
    omega

theorem sr2h2qcfzb_dyad_le (L : ℕ) {r : ℚ} (hr : r ≤ 1) : srDyadicExpExact L r ≤ L := by
  unfold srDyadicExpExact
  have hd : 0 < r.den := r.den_pos
  have h1 : r.num.toNat ≤ r.den := by
    by_cases h0 : r.num ≤ 0
    · simp [Int.toNat_of_nonpos h0]
    · have : (r.num : ℚ) / r.den ≤ 1 := by rw [Rat.num_div_den]; exact hr
      rw [div_le_one (by exact_mod_cast hd)] at this
      have h2 : r.num ≤ (r.den : ℤ) := by exact_mod_cast this
      omega
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm r.den]; exact Nat.mul_le_mul_left _ h1)

theorem sr2h2qcfzb_BC_le {E : Sr2PlanEnv} (P : Sr2hpyPar E) (hN : 0 < P.N) : sr2hpcBC P ≤ P.N := by
  unfold sr2hpcBC
  split_ifs with ht
  · exact hN
  · unfold srExpSizeExact
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (sr2h2qcfzb_dyad_le _ ?_)) (Nat.log2_self_le (by omega))
    have : 0 ≤ srExchRate P.N P.e := by unfold srExchRate; positivity
    have h2 : (0 : ℚ) ≤ srNu2 := by unfold srNu2; norm_num
    linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcfzb` (the two requested names keep the `sr2h2qcfza` prefix: `sr2h2qcfza_layout_bud`, and `sr2h2qcfza_brW` = the pieces below).

## REMAINING (in order)
1. `hbd` (parameter words ≤ space: needs `N, e, wRed, s ≤ space`, a fact about `sr2hpcParT`), `hsp/hCSd/hRJ/hSsp/hRsp/hbase` (positions `< TJ`, avoid `JINV`):
   from `Sr2h2qcfzbLay` + `rowFacts` totals (`PRW+3(rowLo+R)+3 ≤ LAYI`, `LAYI+lo+m < PRT`), `hRcap`, `hcap`, `hAcap` (≤ `cap = B+n+1`; `nInc ≤ Σ szZ ≤ B`, run ≤ n).
2. `Sr2h2qcfw2Env` from the posts of R (RD rows), G (CO/CJ), PCL/PH/ORIG/MW: `e.n := E.x.n`; fields `hrdB hpclB hphB horigB hcoM hcoB hcjB` + `Mem` + `MemB`;
   then `Sr2h2qcfw2Glob`, `Sr2h2qcfw2GlobOK` (layout: `Sr2h2qcfzbLay`), `Sr2h2qcfw2BodyOK` (`hfit`, `hCNT = nPc` from `μ CNT = |keys|` + `km2_bridge_cnt`).
3. `Sr2h2qcfw2Link` per key: `decode idx := (RD row idx words 1..4)`, `shF/poolF/run`, `hLS` (Perm: `(LS i).map decode = pcLay` rows, equal as lists by LayW), `hd3 hshI hpoolI hrunI`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfzb_sz_le {lim : Limits} (K : Sr2h2qcfw2Glob lim) (d : Sr2h2qcfw2PcData) :
    K.szZ d + 1 ≤ sr2h2qcfwbsPcT K d + 1100 := by
  unfold Sr2h2qcfw2Glob.szZ sr2h2qcfwbsPcT sr2h2qcfw2PcBT sr2h2qcfw2CopyT sr2h2qcfw2SlabFT
    sr2h2qcfw2HdrT
  omega

theorem sr2h2qcfzb_sum_le {lim : Limits} (K : Sr2h2qcfw2Glob lim) (dd : ℕ → Sr2h2qcfw2PcData) :
    K.nPc + ∑ j ∈ Finset.range K.nPc, K.szZ (dd j) ≤ K.bsBodyT dd := by
  unfold Sr2h2qcfw2Glob.bsBodyT
  have h : ∑ j ∈ Finset.range K.nPc, (K.szZ (dd j) + 1) ≤
      ∑ j ∈ Finset.range K.nPc, (sr2h2qcfwbsPcT K (dd j) + 1100) :=
    Finset.sum_le_sum fun j _ => sr2h2qcfzb_sz_le K (dd j)
  rw [Finset.sum_add_distrib] at h
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
  omega

theorem sr2h2qcfzb_res_le {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {K : Sr2h2qcfw2Glob lim} {d : Sr2h2qcfw2PcData}
    (L : Sr2h2qcfw2Link G pc K d) :
    sr2h2rPcSz (K.nInc d) d.R d.J d.slab.length K.e.n ≤ sr2h2qcfLocG G pc := by
  have h1 := L.ninc_le
  have hJ : d.J = (G.pcs pc).cols.length := by
    show d.cs.length = _
    rw [L.hcs]; simp
  have hI := L.hIlen
  have hR := L.hR
  have hn := L.hn
  unfold sr2h2rPcSz sr2h2qcfLocG
  rw [hJ, hI, hR, hn]
  have h2 := G.pcEOut pc
  nlinarith [Nat.zero_le (2 ^ ((G.pcs pc).wRed + (G.pcs pc).s)), Nat.zero_le (G.pcEOut pc),
    Nat.zero_le (G.pcLOut pc), Nat.zero_le (G.pcIw2 pc), Nat.zero_le (G.pcSol2 pc)]




/-- **The memory map of stage F around part W.** The tables of W are written at `[RE, LO)` (`LO = RE + 4 + B`, with `B` a bound for
`nPc + Σ szZ` and for the reserved sizes, see `sr2h2qcfza_layout_bud`). All inputs of W lie in `[LO, TJ)` in this order (a chain `prev + size ≤ next`; sizes are capacities, gaps allowed): `RD` (6 per layer record), `PCL`, `PH`, `ORIG`, `CO`, `CJ`, `JINV` (n), `PAR` (10 per tuple), `CW` (6 per column record), `COFF`,
`SW`, `SOFF`, `KEYS` (6 per key), `PRW` (3 per packed row, plus 3), `LAYI` (1 per layer, plus 1), `PRT` (n), `CNT` (1); then the temporary
region `[TJ, TJ + 5 cap)` of W (`TJ = CNT + 1`, `cap = B + n + 1`), last. Fields are the program's running sums. -/
structure Sr2h2qcfzbLay where
  RE : ℕ
  B : ℕ
  n : ℕ
  nSub : ℕ
  nCls : ℕ
  ncj : ℕ
  nT : ℕ
  nCW : ℕ
  nSW : ℕ
  nKeys : ℕ
  nRows : ℕ
  nLays : ℕ
  nRD : ℕ
  space : ℕ
  LO : ℕ
  RD : ℕ
  PCL : ℕ
  PH : ℕ
  ORIG : ℕ
  CO : ℕ
  CJ : ℕ
  JINV : ℕ
  PAR : ℕ
  CW : ℕ
  COFF : ℕ
  SW : ℕ
  SOFF : ℕ
  KEYS : ℕ
  PRW : ℕ
  LAYI : ℕ
  PRT : ℕ
  CNT : ℕ
  TJ : ℕ
  cap : ℕ
  hLO : LO = RE + 4 + B
  hRD : LO ≤ RD
  hPCL : RD + 6 * nRD ≤ PCL
  hPH : PCL + n * nSub ≤ PH
  hORIG : PH + nCls ≤ ORIG
  hCO : ORIG + nSub ≤ CO
  hCJ : CO + (n * nSub + 1) ≤ CJ
  hJINV : CJ + ncj ≤ JINV
  hPAR : JINV + n ≤ PAR
  hCW : PAR + 10 * nT ≤ CW
  hCOFF : CW + 6 * nCW ≤ COFF
  hSW : COFF + (nT + 1) ≤ SW
  hSOFF : SW + 6 * nSW ≤ SOFF
  hKEYS : SOFF + (nT + 1) ≤ KEYS
  hPRW : KEYS + 6 * nKeys ≤ PRW
  hLAYI : PRW + (3 * nRows + 3) ≤ LAYI
  hPRT : LAYI + (nLays + 1) ≤ PRT
  hCNT : PRT + n ≤ CNT
  hTJ : CNT + 1 ≤ TJ
  hcap : cap = B + n + 1
  hspace : TJ + 5 * cap ≤ space

namespace Sr2h2qcfzbLay

variable (z : Sr2h2qcfzbLay)

/-- The tables and the reserved sizes (`PEND`) fit into the space. -/
theorem pend_le {nPc S R : ℕ} (h1 : nPc + S ≤ z.B) (h2 : R ≤ z.B) :
    z.RE + 4 + nPc + S + R ≤ z.space := by
  have := z.hspace
  have := z.hLO; have := z.hTJ; have := z.hcap; have := z.hCNT; have := z.hPRT; have := z.hLAYI
  have := z.hPRW; have := z.hKEYS; have := z.hSOFF; have := z.hSW; have := z.hCOFF; have := z.hCW
  have := z.hPAR; have := z.hJINV; have := z.hCJ; have := z.hCO; have := z.hORIG; have := z.hPH
  have := z.hPCL; have := z.hRD
  omega

/-- The counter cell is inside `[LO, TJ)` and outside `PRT`. -/
theorem cnt_ok : z.LO ≤ z.CNT ∧ z.CNT < z.TJ ∧ (z.CNT < z.PRT ∨ z.PRT + z.n ≤ z.CNT) := by
  have := z.hTJ; have := z.hCNT; have := z.hPRT; have := z.hLAYI
  have := z.hPRW; have := z.hKEYS; have := z.hSOFF; have := z.hSW; have := z.hCOFF; have := z.hCW
  have := z.hPAR; have := z.hJINV; have := z.hCJ; have := z.hCO; have := z.hORIG; have := z.hPH
  have := z.hPCL; have := z.hRD
  refine ⟨by omega, by omega, Or.inr (by omega)⟩

/-- `PRT` is inside `[LO, TJ)`. -/
theorem prt_ok : z.LO ≤ z.PRT ∧ z.PRT + z.n ≤ z.TJ := by
  have := z.hTJ; have := z.hCNT; have := z.hPRT; have := z.hLAYI
  have := z.hPRW; have := z.hKEYS; have := z.hSOFF; have := z.hSW; have := z.hCOFF; have := z.hCW
  have := z.hPAR; have := z.hJINV; have := z.hCJ; have := z.hCO; have := z.hORIG; have := z.hPH
  have := z.hPCL; have := z.hRD
  omega

/-- The tables stay below `LO`: `RE + 4 + nPc + Σ szZ ≤ LO`. -/
theorem fit {nPc S : ℕ} (h1 : nPc + S ≤ z.B) : z.RE + 4 + nPc + S ≤ z.LO := by
  have := z.hLO; omega

end Sr2h2qcfzbLay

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
Prefix `sr2h2qcfzb`. `Sr2h2qcfzbIn` bundles the word-level facts that the assembler proves from the posts of parts R, G, K, P, C and the
prologue (PCL, PH, ORIG copies), together with the layout record. `sr2h2qcfzb_rdw`: the words 1..4 of an RD row are the layer.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- All word-level inputs of part W (everything is about the memory `μ` at entry of W). `clo, sb` are the root-CSR data of part G. -/
structure Sr2h2qcfzbIn {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) {nPools : ℕ} (orig : Fin nSub → Fin nPools) (lim : Limits)
    (μ : ℕ → ℤ) (z : Sr2h2qcfzbLay) (LI : List ℕ) (clo sb : ℕ → ℕ) : Prop where
  hn : z.n = E.x.n
  hnSub : z.nSub = nSub
  hnCls : z.nCls = Fr.F.nCls
  hspace : z.space = lim.space
  hnRD : (sr2h2qcfzbAll E sub Fr lab).length ≤ z.nRD
  hncj : sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ z.ncj
  hnT : lab.nT ≤ z.nT
  hnKeys : (sr2hp2cKeys E sub Fr lab).length ≤ z.nKeys
  hnCW : sr2h2qcfzbC0 sub Fr lab lab.nT ≤ z.nCW
  hnSW : sr2h2qcfzbS0 sub Fr lab lab.nT ≤ z.nSW
  hnRows : sr2h2qcfkRowOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length ≤ z.nRows
  hnLays : sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length ≤ z.nLays
  hLIlen : LI.length = sr2h2qcfkLayOff E sub Fr lab (sr2h2qcfkTC E sub Fr lab).length
  -- R
  hRD : sr2h2qcfrrRows μ z.RD (sr2h2qcfzbAll E sub Fr lab)
  -- prologue copies
  hPCL : ∀ (v : Fin E.x.n) (a : Fin nSub), μ (z.PCL + (v.val * nSub + a.val)) = ((Fr.F.cls (v, a)).val : ℕ)
  hPH : ∀ c : Fin Fr.F.nCls, μ (z.PH + c.val) = ((Fr.ξ c.val).val : ℕ)
  hORIG : ∀ a : Fin nSub, μ (z.ORIG + a.val) = ((orig a).val : ℕ)
  -- G
  hsbl : ∀ j, sb j < nSub
  hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val
  hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
    0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty
  hCO : ∀ i ≤ E.x.n * nSub, μ (z.CO + i) = (sr2h2qcfgPre clo E.x.n nSub sb i : ℕ)
  hPre : sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ E.x.n * E.x.n
  hSeg : ∀ k < E.x.n * nSub, SegN μ (z.CJ + sr2h2qcfgPre clo E.x.n nSub sb k)
    ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k).map (· % E.x.n))
  hJ0 : ∀ j < E.x.n, μ (z.JINV + j) = 0
  -- K
  hKEYS : SegN μ z.KEYS (sr2h2qcfkKeyW E sub Fr lab)
  hPRW : SegN μ z.PRW (sr2h2qcfkPrwW E sub Fr lab)
  hLAYI : SegN μ z.LAYI LI
  hCNT : μ z.CNT = ((sr2hp2cKeys E sub Fr lab).length : ℕ)
  hLI : ∀ g (hg : g < (sr2h2qcfzbLayL sub Fr lab).length), LI.getD g 0 < (sr2h2qcfzbAll E sub Fr lab).length ∧
    (((sr2h2qcfzbAll E sub Fr lab).getD (LI.getD g 0) []).getD 1 0 = (((sr2h2qcfzbLayL sub Fr lab)[g]).1.1.val : ℤ)) ∧
    (((sr2h2qcfzbAll E sub Fr lab).getD (LI.getD g 0) []).getD 2 0 = (((sr2h2qcfzbLayL sub Fr lab)[g]).1.2.val : ℤ)) ∧
    (((sr2h2qcfzbAll E sub Fr lab).getD (LI.getD g 0) []).getD 3 0 = (((sr2h2qcfzbLayL sub Fr lab)[g]).2.1.val : ℤ)) ∧
    (((sr2h2qcfzbAll E sub Fr lab).getD (LI.getD g 0) []).getD 4 0 = (((sr2h2qcfzbLayL sub Fr lab)[g]).2.2.val : ℤ))
  -- P, C
  hCP : Sr2h2qcfzbCP sub Fr lab μ z.PAR z.COFF z.CW z.SW z.SOFF z.PRT
  hsw : (lim.space : ℤ) ≤ lim.word
  /-- per-value word bound by polynomial quantities of the stage only (no `lim.space`, no base address) -/
  hword : 64 * (2 ^ E.w + E.x.n * nSub + E.x.n + nSub + Fr.F.nCls +
      sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) + (sr2h2qcfzbAll E sub Fr lab).length + z.cap + 1) ≤ lim.word
  hpools : nPools ≤ lim.space

section Rdw

variable {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The words 1..4 of row `q` of RD are the layer. -/
theorem sr2h2qcfzb_rdw {q : ℕ} (hq : q < (sr2h2qcfzbAll E sub Fr lab).length) :
    ∃ x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub),
      ((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 1 0 = (x.1.1.val : ℤ) ∧
      ((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 2 0 = (x.1.2.val : ℤ) ∧
      ((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 3 0 = (x.2.1.val : ℤ) ∧
      ((sr2h2qcfzbAll E sub Fr lab).getD q []).getD 4 0 = (x.2.2.val : ℤ) := by
  obtain ⟨τ, hτ, x, hx, -, -, -, -, ew⟩ := sr2h2qcfzb_words E sub Fr lab hq
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [ew 1 (by norm_num)]; simp [sr2h2qcfrrRec]
  · rw [ew 2 (by norm_num)]; simp [sr2h2qcfrrRec]
  · rw [ew 3 (by norm_num)]; simp [sr2h2qcfrrRec]
  · rw [ew 4 (by norm_num)]; simp [sr2h2qcfrrRec]

end Rdw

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
# Hub planner core, stage F, part K: the walk code (`ModSr2Hub2PlanQCoreFRamKWalk`)

Prefix `sr2h2qcfw`. Args `[0 MS, 1 LY, 2 nL, 3 cap, 4 CS, 5 LO, 6 ST]`, counter local `7`.
`MS[j]` = mass of layer `j`; layer record `j` at `LY + 6 j` (words `1..4` = `R.1, R.2, D.1, D.2`).
State cells `ST + 0..5 = acc, c, cur, pos, la, nb` (`nb = (acc / cap + 1) * cap`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The locals of the walk. -/
def sr2h2qcfwL (MS LY nL cap CS LO HD j acc c cur pos la nb m b : ℕ) : List ℤ :=
  [(MS : ℤ), LY, nL, cap, CS, LO, HD, j, acc, c, cur, pos, la, nb, m, b]

/-- Opening a block (local `15` = block + 1): close the previous block's open chunk, reset. -/
def sr2h2qcfwNew : Stmt :=
  .ite (v 15 =' v 10) .skip (
    .ite (v 10 =' k 0) .skip
      (.store (v 4 +' v 11) (v 9) ;; .set 11 (v 11 +' k 1)) ;;
    .set 10 (v 15) ;; .set 8 (k 0) ;; .set 9 (k 0) ;; .set 13 (v 3))

/-- Copying the layer record. -/
def sr2h2qcfwCopy : Stmt :=
  .store (v 5 +' v 12 *' k 4) (M (v 1 +' v 7 *' k 6 +' k 1)) ;;
  .store (v 5 +' v 12 *' k 4 +' k 1) (M (v 1 +' v 7 *' k 6 +' k 2)) ;;
  .store (v 5 +' v 12 *' k 4 +' k 2) (M (v 1 +' v 7 *' k 6 +' k 3)) ;;
  .store (v 5 +' v 12 *' k 4 +' k 3) (M (v 1 +' v 7 *' k 6 +' k 4)) ;;
  .set 12 (v 12 +' k 1)

/-- Emitting zeros for the skipped chunks. -/
def sr2h2qcfwZeros : Stmt :=
  .while (v 13 <' v 8 +' k 1)
    (.store (v 4 +' v 11) (k 0) ;; .set 11 (v 11 +' k 1) ;; .set 13 (v 13 +' v 3))

/-- Adding the layer's mass (local `14`). -/
def sr2h2qcfwAdd : Stmt :=
  .set 8 (v 8 +' v 14) ;; .set 9 (v 9 +' k 1) ;;
  .ite (v 8 <' v 13) .skip (
    .store (v 4 +' v 11) (v 9) ;; .set 11 (v 11 +' k 1) ;; .set 9 (k 0) ;;
    .set 13 (v 13 +' v 3) ;; sr2h2qcfwZeros)

/-- One layer. -/
def sr2h2qcfwRound : Stmt :=
  .set 14 (M (v 0 +' v 7)) ;;
  .ite (k 0 <' v 14)
    (.set 15 (M (v 1 +' v 7 *' k 6 +' k 1) +' k 1) ;;
      sr2h2qcfwNew ;; sr2h2qcfwCopy ;; sr2h2qcfwAdd) .skip

/-- The walk. -/
def sr2h2qcfwBody : Stmt :=
  .set 8 (k 0) ;; .set 9 (k 0) ;; .set 10 (k 0) ;; .set 11 (k 0) ;; .set 12 (k 0) ;;
  .set 13 (v 3) ;;
  Stmt.for 7 (v 2) sr2h2qcfwRound ;;
  .ite (v 10 =' k 0) .skip
    (.store (v 4 +' v 11) (v 9) ;; .set 11 (v 11 +' k 1)) ;;
  .store (v 6) (v 11) ;; .store (v 6 +' k 1) (v 12) ;;
  .set 0 (k 0)


section Frag
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **Opening a block.** -/
theorem sr2h2qcfw_new_ends {MS LY nL cap CS LO HD j la m bj : ℕ} {st : Sr2h2qcfkfS}
    {μ : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hS : SegN μ CS st.out) (hsp : CS + (sr2h2qcfkfNew st bj).out.length ≤ lim.space)
    (hpos : ((sr2h2qcfkfNew st bj).out.length : ℤ) ≤ lim.word) :
    Ends lim P d sr2h2qcfwNew
      ⟨frame (sr2h2qcfwL MS LY nL cap CS LO HD j st.acc st.c st.cur st.out.length la
        ((st.acc / cap + 1) * cap) m (bj + 1)), μ⟩ 40
      fun σ' => σ'.loc = frame (sr2h2qcfwL MS LY nL cap CS LO HD j (sr2h2qcfkfNew st bj).acc
        (sr2h2qcfkfNew st bj).c (sr2h2qcfkfNew st bj).cur (sr2h2qcfkfNew st bj).out.length la
        (((sr2h2qcfkfNew st bj).acc / cap + 1) * cap) m (bj + 1)) ∧
        SegN σ'.mem CS (sr2h2qcfkfNew st bj).out ∧
        ∀ a, (a < CS + st.out.length ∨ CS + (sr2h2qcfkfNew st bj).out.length ≤ a) → σ'.mem a = μ a := by
  unfold sr2h2qcfwNew sr2h2qcfwL
  by_cases hm : st.cur = bj + 1
  · have e : sr2h2qcfkfNew st bj = st := by unfold sr2h2qcfkfNew; rw [if_pos hm]
    rw [e]
    light_if h1 h2 : ((bj + 1 : ℕ) : ℤ) = (st.cur : ℤ)
    · light_skip
      exact ⟨rfl, hS, fun _ _ => rfl⟩
    · exact absurd (by omega) h2
  · light_if h1 h2 : ((bj + 1 : ℕ) : ℤ) = (st.cur : ℤ)
    · exact absurd (by omega) hm
    · have eN : sr2h2qcfkfNew st bj =
          ⟨st.out ++ (if st.cur = 0 then [] else [st.c]), 0, 0, bj + 1⟩ := by
        unfold sr2h2qcfkfNew; rw [if_neg hm]
      rw [eN]
      light_if h3 h4 : ((st.cur : ℕ) : ℤ) = ((0 : ℕ) : ℤ)
      · have hz : st.cur = 0 := by exact_mod_cast h3
        simp only [hz, if_true, List.append_nil]
        light_set ((bj + 1 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        light_set cap
        refine ⟨?_, hS, fun _ _ => rfl⟩
        simp [setLocal]
      · have hz : st.cur ≠ 0 := by intro h; apply h4; rw [h]
        simp only [hz, if_false]
        simp only [eN, hz, if_false, List.length_append, List.length_cons, List.length_nil]
          at hsp hpos
        have hp : ((CS : ℤ) + (st.out.length : ℤ)).toNat = CS + st.out.length := by omega
        light_store (CS + st.out.length) (st.c : ℤ) using hp
        light_set ((st.out.length + 1 : ℕ) : ℤ)
        light_set ((bj + 1 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        light_set cap
        refine ⟨by simp [setLocal], ?_, fun a ha => ?_⟩
        · simpa using hS.snoc st.c
        · simp only [List.length_append, List.length_cons, List.length_nil] at ha
          simp only [Function.update_apply]
          rw [if_neg (by omega)]


set_option maxHeartbeats 4000000 in
/-- **Copying the layer record** (four words at `LO + 4 la`). -/
theorem sr2h2qcfw_copy_ends {MS LY nL cap CS LO HD j acc c cur pos la nb m b : ℕ} {ly : List ℕ}
    {μ : ℕ → ℤ} (w : Fin 4 → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hS : SegN μ LO ly) (hly : ly.length = 4 * la)
    (hw : ∀ i : Fin 4, μ (LY + 6 * j + 1 + i.val) = (w i : ℤ))
    (hLY : LY + 6 * j + 5 ≤ lim.space) (hLO : LO + 4 * la + 4 ≤ lim.space)
    (hdis : LO + 4 * la + 4 ≤ LY + 6 * j + 1 ∨ LY + 6 * j + 5 ≤ LO)
    (hwd : ∀ i : Fin 4, (w i : ℤ) ≤ lim.word) (hla : (la : ℤ) + 1 ≤ lim.word) :
    Ends lim P d sr2h2qcfwCopy
      ⟨frame (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos la nb m b), μ⟩ 120
      fun σ' => σ'.loc = frame (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos (la + 1) nb m b) ∧
        SegN σ'.mem LO (ly ++ [w 0, w 1, w 2, w 3]) ∧
        ∀ a, (a < LO + 4 * la ∨ LO + 4 * la + 4 ≤ a) → σ'.mem a = μ a := by
  have e0 := hw 0
  have e1 := hw 1
  have e2 := hw 2
  have e3 := hw 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  replace e3 : μ (LY + 6 * j + 1 + 3) = (w 3 : ℤ) := by simpa using e3
  have r0 : μ (((LY : ℤ) + (j : ℤ) * 6 + 1).toNat) = (w 0 : ℤ) := by
    have : ((LY : ℤ) + (j : ℤ) * 6 + 1).toNat = LY + 6 * j + 1 + 0 := by omega
    rw [this]; exact e0
  have r1 : μ (((LY : ℤ) + (j : ℤ) * 6 + 2).toNat) = (w 1 : ℤ) := by
    have : ((LY : ℤ) + (j : ℤ) * 6 + 2).toNat = LY + 6 * j + 1 + 1 := by omega
    rw [this]; exact e1
  have r2 : μ (((LY : ℤ) + (j : ℤ) * 6 + 3).toNat) = (w 2 : ℤ) := by
    have : ((LY : ℤ) + (j : ℤ) * 6 + 3).toNat = LY + 6 * j + 1 + 2 := by omega
    rw [this]; exact e2
  have r3 : μ (((LY : ℤ) + (j : ℤ) * 6 + 4).toNat) = (w 3 : ℤ) := by
    have : ((LY : ℤ) + (j : ℤ) * 6 + 4).toNat = LY + 6 * j + 1 + 3 := by omega
    rw [this]; exact e3
  have a0 : ((LO : ℤ) + (la : ℤ) * 4).toNat = LO + 4 * la := by omega
  have a1 : ((LO : ℤ) + (la : ℤ) * 4 + 1).toNat = LO + 4 * la + 1 := by omega
  have a2 : ((LO : ℤ) + (la : ℤ) * 4 + 2).toNat = LO + 4 * la + 2 := by omega
  have a3 : ((LO : ℤ) + (la : ℤ) * 4 + 3).toNat = LO + 4 * la + 3 := by omega
  have h0 := hwd 0
  have h1 := hwd 1
  have h2 := hwd 2
  have h3 := hwd 3
  have r1' : Function.update μ (LO + 4 * la) (w 0 : ℤ) (((LY : ℤ) + (j : ℤ) * 6 + 2).toNat) =
      (w 1 : ℤ) := by rw [Function.update_of_ne (by omega)]; exact r1
  have r2' : Function.update (Function.update μ (LO + 4 * la) (w 0 : ℤ)) (LO + 4 * la + 1) (w 1 : ℤ)
      (((LY : ℤ) + (j : ℤ) * 6 + 3).toNat) = (w 2 : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact r2
  have r3' : Function.update (Function.update (Function.update μ (LO + 4 * la) (w 0 : ℤ))
      (LO + 4 * la + 1) (w 1 : ℤ)) (LO + 4 * la + 2) (w 2 : ℤ)
      (((LY : ℤ) + (j : ℤ) * 6 + 4).toNat) = (w 3 : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact r3
  unfold sr2h2qcfwCopy sr2h2qcfwL
  light_store (LO + 4 * la) (w 0 : ℤ) using r0, a0
  light_store (LO + 4 * la + 1) (w 1 : ℤ) using r1', a1
  light_store (LO + 4 * la + 2) (w 2 : ℤ) using r2', a2
  light_store (LO + 4 * la + 3) (w 3 : ℤ) using r3', a3
  light_set ((la + 1 : ℕ) : ℤ)
  refine ⟨by simp [setLocal], ?_, fun a ha => ?_⟩
  · have s1 := hS.snoc (w 0)
    have s2 := s1.snoc (w 1)
    have s3 := s2.snoc (w 2)
    have s4 := s3.snoc (w 3)
    simpa [hly, Nat.add_assoc, List.append_assoc] using s4
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]


set_option maxHeartbeats 4000000 in
/-- **The zero emission loop**: `r` rounds, one zero each. -/
theorem sr2h2qcfw_zeros_ends {MS LY nL cap CS LO HD j acc c cur la m b nb r : ℕ} {out : List ℕ}
    {μ : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hS : SegN μ CS out) (hsp : CS + out.length + r ≤ lim.space)
    (hcap : 0 < cap) (hr1 : ∀ i < r, nb + i * cap ≤ acc) (hr2 : acc < nb + r * cap)
    (hw : nb + r * cap + cap + acc + 1 ≤ lim.word) (hpw : out.length + r + 1 ≤ lim.word) :
    Ends lim P d sr2h2qcfwZeros
      ⟨frame (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur out.length la nb m b), μ⟩
      (r * 40 + 20)
      fun σ' => σ'.loc = frame (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur (out.length + r) la
          (nb + r * cap) m b) ∧ SegN σ'.mem CS (out ++ List.replicate r 0) ∧
        ∀ a, (a < CS + out.length ∨ CS + out.length + r ≤ a) → σ'.mem a = μ a := by
  unfold sr2h2qcfwZeros
  refine (Ends.while (fun i σ => σ.loc = frame (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur
      (out.length + i) la (nb + i * cap) m b) ∧ SegN σ.mem CS (out ++ List.replicate i 0) ∧
      ∀ a, (a < CS + out.length ∨ CS + out.length + i ≤ a) → σ.mem a = μ a) r (fun _ => 30)
    ⟨by simp, by simpa using hS, fun _ _ => rfl⟩ ?_ ?_).mono ?_ (fun _ h => h)
  · rintro i σ hi ⟨hl, hSi, hfr⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hSi hfr
    subst hl
    unfold sr2h2qcfwL
    have hic : (i : ℤ) * cap ≤ (r : ℤ) * cap := by exact_mod_cast Nat.mul_le_mul_right cap hi.le
    have h1 : (nb : ℤ) + i * cap ≤ acc := by exact_mod_cast hr1 i hi
    have h2 : (nb : ℤ) + r * cap + cap + acc + 1 ≤ lim.word := by exact_mod_cast hw
    have hnn : (0 : ℤ) ≤ (i : ℤ) * cap := by positivity
    have hnr : (0 : ℤ) ≤ (r : ℤ) * cap := by positivity
    refine ⟨by light_side, by light_side, ?_⟩
    have hp : ((CS : ℤ) + ((out.length + i : ℕ) : ℤ)).toNat = CS + (out.length + i) := by omega
    light_store (CS + (out.length + i)) (0 : ℤ) using hp
    light_set ((out.length + i + 1 : ℕ) : ℤ)
    light_set ((nb + i * cap + cap : ℕ) : ℤ)
    refine ⟨by simp [setLocal]; ring_nf, ?_, fun a ha => ?_⟩
    · simpa [List.replicate_succ', List.append_assoc] using hSi.snoc 0
    · simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact hfr a (by omega)
  · rintro σ ⟨hl, hSi, hfr⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hSi hfr
    subst hl
    unfold sr2h2qcfwL
    have h2 : (nb : ℤ) + r * cap + cap + acc + 1 ≤ lim.word := by exact_mod_cast hw
    have hnr : (0 : ℤ) ≤ (r : ℤ) * cap := by positivity
    have h3 : (acc : ℤ) < nb + r * cap := by exact_mod_cast hr2
    exact ⟨by light_side, by light_side, rfl, hSi, hfr⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Cond.cost, Expr.cost]
    omega


theorem sr2h2qcfw_div_eq_iff (cap acc m : ℕ) (hcap : 0 < cap) :
    (acc + m) / cap = acc / cap ↔ acc + m < (acc / cap + 1) * cap := by
  have h1 : acc / cap ≤ (acc + m) / cap := Nat.div_le_div_right (Nat.le_add_right _ _)
  constructor
  · intro h
    have := (Nat.div_lt_iff_lt_mul hcap).1 (show (acc + m) / cap < acc / cap + 1 by omega)
    exact this
  · intro h
    have := (Nat.div_lt_iff_lt_mul hcap).2 h
    omega

set_option maxHeartbeats 4000000 in
/-- **Adding a layer's mass.** -/
theorem sr2h2qcfw_add_ends {MS LY nL cap CS LO HD j la m b : ℕ} {st : Sr2h2qcfkfS}
    {μ : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hcap : 0 < cap) (hm : 0 < m)
    (hS : SegN μ CS st.out)
    (hsp : CS + (sr2h2qcfkfAdd cap st m).out.length ≤ lim.space)
    (hw : 2 * (st.acc + m) + 2 * cap + (sr2h2qcfkfAdd cap st m).out.length + st.c + 4 ≤ lim.word) :
    Ends lim P d sr2h2qcfwAdd
      ⟨frame (sr2h2qcfwL MS LY nL cap CS LO HD j st.acc st.c st.cur st.out.length la
        ((st.acc / cap + 1) * cap) m b), μ⟩
      (((sr2h2qcfkfAdd cap st m).out.length - st.out.length) * 45 + 100)
      fun σ' => σ'.loc = frame (sr2h2qcfwL MS LY nL cap CS LO HD j (sr2h2qcfkfAdd cap st m).acc
        (sr2h2qcfkfAdd cap st m).c (sr2h2qcfkfAdd cap st m).cur (sr2h2qcfkfAdd cap st m).out.length
        la (((sr2h2qcfkfAdd cap st m).acc / cap + 1) * cap) m b) ∧
        SegN σ'.mem CS (sr2h2qcfkfAdd cap st m).out ∧
        ∀ a, (a < CS + st.out.length ∨ CS + (sr2h2qcfkfAdd cap st m).out.length ≤ a) →
          σ'.mem a = μ a := by
  unfold sr2h2qcfwAdd sr2h2qcfwL
  light_set ((st.acc + m : ℕ) : ℤ)
  light_set ((st.c + 1 : ℕ) : ℤ)
  have hd := sr2h2qcfw_div_eq_iff cap st.acc m hcap
  by_cases hq : (st.acc + m) / cap = st.acc / cap
  · have e : sr2h2qcfkfAdd cap st m = ⟨st.out, st.acc + m, st.c + 1, st.cur⟩ := by
      unfold sr2h2qcfkfAdd; rw [if_pos hq]
    rw [e]
    light_if h1 h2 : (((st.acc + m : ℕ) : ℤ) < (((st.acc / cap + 1) * cap : ℕ) : ℤ))
    · light_skip
      refine ⟨?_, hS, fun _ _ => rfl⟩
      simp only [setLocal, hq]
    · exact absurd (by exact_mod_cast hd.1 hq) h2
  · set r := (st.acc + m) / cap - st.acc / cap - 1 with hr
    have e : sr2h2qcfkfAdd cap st m =
        ⟨st.out ++ ((st.c + 1) :: List.replicate r 0), st.acc + m, 0, st.cur⟩ := by
      unfold sr2h2qcfkfAdd; rw [if_neg hq]
    have hmono : st.acc / cap ≤ (st.acc + m) / cap := Nat.div_le_div_right (Nat.le_add_right _ _)
    have hq1 : st.acc / cap + 1 ≤ (st.acc + m) / cap := by omega
    rw [e]
    rw [e] at hsp hw
    generalize hnb0 : (st.acc / cap + 1) * cap = nb0 at *
    light_if h1 h2 : (((st.acc + m : ℕ) : ℤ) < ((nb0 : ℕ) : ℤ))
    · exact absurd (hd.2 (by exact_mod_cast h1)) hq
    · have hnb : nb0 ≤ st.acc + m := by
        have : ¬ (st.acc + m < nb0) := fun h => h2 (by exact_mod_cast h)
        omega
      have hp : ((CS : ℤ) + (st.out.length : ℤ)).toNat = CS + st.out.length := by omega
      simp only [List.length_append, List.length_cons, List.length_replicate] at hsp hw
      have hQr : (st.acc + m) / cap = st.acc / cap + 1 + r := by omega
      have hQc : (st.acc + m) / cap * cap ≤ st.acc + m := Nat.div_mul_le_self _ _
      have hQc2 : st.acc + m < ((st.acc + m) / cap + 1) * cap :=
        (Nat.div_lt_iff_lt_mul hcap).1 (Nat.lt_succ_self _)
      have hQe : (st.acc + m) / cap * cap = st.acc / cap * cap + cap + r * cap := by
        rw [hQr]; ring
      have hnb' : nb0 = st.acc / cap * cap + cap := by rw [← hnb0]; ring
      have hr1 : ∀ i < r, nb0 + cap + i * cap ≤ st.acc + m := by
        intro i hi
        have : i * cap + cap ≤ r * cap := by nlinarith
        omega
      have hr2 : st.acc + m < nb0 + cap + r * cap := by
        have : ((st.acc + m) / cap + 1) * cap = (st.acc + m) / cap * cap + cap := by ring
        omega
      light_store (CS + st.out.length) ((st.c + 1 : ℕ) : ℤ) using hp
      light_set ((st.out.length + 1 : ℕ) : ℤ)
      light_set ((0 : ℕ) : ℤ)
      light_set ((nb0 + cap : ℕ) : ℤ)
      have hz := sr2h2qcfw_zeros_ends (lim := lim) (P := P) (d := d) (MS := MS) (LY := LY)
        (nL := nL) (cap := cap) (CS := CS) (LO := LO) (HD := HD) (j := j) (acc := st.acc + m)
        (c := 0) (cur := st.cur) (la := la) (m := m) (b := b)
        (nb := nb0 + cap) (r := r) (out := st.out ++ [st.c + 1])
        (μ := Function.update μ (CS + st.out.length) ((st.c + 1 : ℕ) : ℤ)) hsw h100
        (by simpa using hS.snoc (st.c + 1)) (by simp; omega) hcap hr1 hr2 (by omega) (by simp; omega)
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
        at hz ⊢
      have hs : ∀ μx : ℕ → ℤ, (⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal
          [(MS : ℤ), LY, nL, cap, CS, LO, HD, j, st.acc, st.c, st.cur, st.out.length, la, nb0, m, b]
          8 ((st.acc + m : ℕ) : ℤ)) 9 ((st.c + 1 : ℕ) : ℤ)) 11 ((st.out.length + 1 : ℕ) : ℤ))
          9 ((0 : ℕ) : ℤ)) 13 ((nb0 + cap : ℕ) : ℤ)), μx⟩ : State) =
          ⟨frame (sr2h2qcfwL MS LY nL cap CS LO HD j (st.acc + m) 0 st.cur (st.out.length + 1) la
            (nb0 + cap) m b), μx⟩ := by
        intro μx; simp [setLocal, sr2h2qcfwL]
      rw [hs]
      have hnbf : nb0 + cap + r * cap = ((st.acc + m) / cap + 1) * cap := by
        rw [add_mul, one_mul]; omega
      refine Ends.pieceThen hz ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      rintro σ' ⟨h1, h2, h3⟩
      refine Ends.skip ⟨?_, ?_, fun a ha => ?_⟩
      · rw [h1]; simp only [sr2h2qcfwL]
        rw [hnbf]; congr 2 <;> simp <;> omega
      · simpa [List.append_assoc] using h2
      · rw [h3 a (by omega)]
        simp only [Function.update_apply]
        rw [if_neg (by omega)]


/-- The state after `j` items. -/
def sr2h2qcfwSt (cap : ℕ) (it : ℕ → ℕ × ℕ) : ℕ → Sr2h2qcfkfS
  | 0 => ⟨[], 0, 0, 0⟩
  | j + 1 => sr2h2qcfkfStep cap (sr2h2qcfwSt cap it j) (it j)

/-- The copied layer words after `j` items. -/
def sr2h2qcfwLy (mm : ℕ → ℕ) (lw : ℕ → Fin 4 → ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => sr2h2qcfwLy mm lw j ++ (if 0 < mm j then [lw j 0, lw j 1, lw j 2, lw j 3] else [])

/-- The number of active layers among the first `j`. -/
def sr2h2qcfwLa (mm : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sr2h2qcfwLa mm j + (if 0 < mm j then 1 else 0)

theorem sr2h2qcfw_ly_len (mm : ℕ → ℕ) (lw : ℕ → Fin 4 → ℕ) (j : ℕ) :
    (sr2h2qcfwLy mm lw j).length = 4 * sr2h2qcfwLa mm j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [sr2h2qcfwLy, sr2h2qcfwLa, List.length_append, ih]
    split_ifs <;> simp <;> omega

/-- Layout and data of the walk. -/
structure Sr2h2qcfwP (lim : Limits) where
  MS : ℕ
  LY : ℕ
  nL : ℕ
  cap : ℕ
  CS : ℕ
  LO : ℕ
  HD : ℕ
  nC : ℕ
  nA : ℕ
  mm : ℕ → ℕ
  lw : ℕ → Fin 4 → ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfwP
variable {lim : Limits} (p : Sr2h2qcfwP lim)

/-- The items of the fold. -/
def it : ℕ → ℕ × ℕ := fun j => (p.lw j 0, p.mm j)

/-- Facts about the memory and the layout. -/
structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  cap_pos : 0 < p.cap
  mMS : ∀ j < p.nL, p.μ0 (p.MS + j) = (p.mm j : ℤ)
  mLW : ∀ j < p.nL, ∀ i : Fin 4, p.μ0 (p.LY + 6 * j + 1 + i.val) = (p.lw j i : ℤ)
  spMS : p.MS + p.nL ≤ lim.space
  spLY : p.LY + 6 * p.nL ≤ lim.space
  spCS : p.CS + p.nC ≤ lim.space
  spLO : p.LO + 4 * p.nA ≤ lim.space
  d1 : p.MS + p.nL ≤ p.LY ∨ p.LY + 6 * p.nL ≤ p.MS
  d2 : p.MS + p.nL ≤ p.CS ∨ p.CS + p.nC ≤ p.MS
  d3 : p.MS + p.nL ≤ p.LO ∨ p.LO + 4 * p.nA ≤ p.MS
  d4 : p.LY + 6 * p.nL ≤ p.CS ∨ p.CS + p.nC ≤ p.LY
  d5 : p.LY + 6 * p.nL ≤ p.LO ∨ p.LO + 4 * p.nA ≤ p.LY
  d6 : p.CS + p.nC ≤ p.LO ∨ p.LO + 4 * p.nA ≤ p.CS
  hnC : ∀ j ≤ p.nL, (sr2h2qcfwSt p.cap p.it j).out.length ≤ p.nC
  hnA : sr2h2qcfwLa p.mm p.nL ≤ p.nA
  hW : 2 * (∑ j ∈ Finset.range p.nL, p.mm j) + 2 * p.cap + p.nC + p.nL + p.nA + 10 ≤ lim.word
  hwd : ∀ j < p.nL, ∀ i : Fin 4, (p.lw j i : ℤ) + 1 ≤ lim.word
  hnCF : (sr2h2qcfwSt p.cap p.it p.nL).out.length +
    (if (sr2h2qcfwSt p.cap p.it p.nL).cur = 0 then 0 else 1) ≤ p.nC

/-- The loop invariant before round `j`. -/
def I (j : ℕ) (σ : State) : Prop :=
  ∃ m0 b0 : ℕ, σ.loc = frame (sr2h2qcfwL p.MS p.LY p.nL p.cap p.CS p.LO p.HD j
      (sr2h2qcfwSt p.cap p.it j).acc (sr2h2qcfwSt p.cap p.it j).c (sr2h2qcfwSt p.cap p.it j).cur
      (sr2h2qcfwSt p.cap p.it j).out.length (sr2h2qcfwLa p.mm j)
      (((sr2h2qcfwSt p.cap p.it j).acc / p.cap + 1) * p.cap) m0 b0) ∧
    SegN σ.mem p.CS (sr2h2qcfwSt p.cap p.it j).out ∧ SegN σ.mem p.LO (sr2h2qcfwLy p.mm p.lw j) ∧
    ∀ a, (a < p.CS ∨ p.CS + p.nC ≤ a) → (a < p.LO ∨ p.LO + 4 * p.nA ≤ a) → σ.mem a = p.μ0 a

end Sr2h2qcfwP

theorem sr2h2qcfw_segN_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℕ} (h : SegN μ a l)
    (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : SegN μ' a l :=
  Seg.congr h (by simpa using he)

theorem sr2h2qcfw_foldl_eq (cap : ℕ) (it : ℕ → ℕ × ℕ) (n : ℕ) :
    ((List.range n).map it).foldl (sr2h2qcfkfStep cap) ⟨[], 0, 0, 0⟩ = sr2h2qcfwSt cap it n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    rfl

theorem sr2h2qcfw_fold_eq (cap : ℕ) (it : ℕ → ℕ × ℕ) (n : ℕ) :
    sr2h2qcfkfFold cap ((List.range n).map it) =
      (sr2h2qcfwSt cap it n).out ++
        (if (sr2h2qcfwSt cap it n).cur = 0 then [] else [(sr2h2qcfwSt cap it n).c]) := by
  unfold sr2h2qcfkfFold
  rw [sr2h2qcfw_foldl_eq]

theorem sr2h2qcfw_la_mono (mm : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    sr2h2qcfwLa mm a ≤ sr2h2qcfwLa mm b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · have := ih (by omega); simp only [sr2h2qcfwLa]; omega

theorem sr2h2qcfw_st_bound (cap : ℕ) (mm : ℕ → ℕ) (it : ℕ → ℕ × ℕ) (hit : ∀ j, (it j).2 = mm j) :
    ∀ j, (sr2h2qcfwSt cap it j).acc ≤ ∑ i ∈ Finset.range j, mm i ∧ (sr2h2qcfwSt cap it j).c ≤ j := by
  intro j
  induction j with
  | zero => simp [sr2h2qcfwSt]
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ]
    simp only [sr2h2qcfwSt, sr2h2qcfkfStep, hit]
    by_cases hz : mm j = 0
    · simp only [hz, if_true]; omega
    · rw [if_neg hz]
      have hn : (sr2h2qcfkfNew (sr2h2qcfwSt cap it j) (it j).1).acc ≤ (sr2h2qcfwSt cap it j).acc ∧
          (sr2h2qcfkfNew (sr2h2qcfwSt cap it j) (it j).1).c ≤ (sr2h2qcfwSt cap it j).c := by
        unfold sr2h2qcfkfNew; split_ifs <;> simp
      generalize sr2h2qcfkfNew (sr2h2qcfwSt cap it j) (it j).1 = s1 at hn
      unfold sr2h2qcfkfAdd
      split_ifs <;> simp <;> omega



theorem sr2h2qcfw_L15 (MS LY nL cap CS LO HD j acc c cur pos la nb m b0 b : ℕ) :
    setLocal (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos la nb m b0) 15 (b : ℤ) =
      sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos la nb m b := by
  simp [sr2h2qcfwL, setLocal]

theorem sr2h2qcfw_L14 (MS LY nL cap CS LO HD j acc c cur pos la nb m0 b0 m : ℕ) :
    setLocal (sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos la nb m0 b0) 14 (m : ℤ) =
      sr2h2qcfwL MS LY nL cap CS LO HD j acc c cur pos la nb m b0 := by
  simp [sr2h2qcfwL, setLocal]

set_option maxHeartbeats 8000000 in
/-- **One round of the walk** (layer `j`). -/
theorem sr2h2qcfw_round_ends (p : Sr2h2qcfwP lim) (hok : p.Ok) {j : ℕ} (hj : j < p.nL) {σ : State}
    (hI : p.I j σ) :
    Ends lim P d sr2h2qcfwRound σ
      (320 + 45 * ((sr2h2qcfwSt p.cap p.it (j + 1)).out.length -
        (sr2h2qcfwSt p.cap p.it j).out.length))
      fun σ' => σ'.loc 7 = j ∧ p.I (j + 1) ⟨Function.update σ'.loc 7 ((j : ℤ) + 1), σ'.mem⟩ := by
  obtain ⟨m0, b0, hl, hSC, hSL, hfr⟩ := hI
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hSC hSL hfr
  subst hl
  obtain ⟨hsw, h100, hcap, mMS, mLW, spMS, spLY, spCS, spLO, d1, d2, d3, d4, d5, d6, hnC, hnA,
    hW, hwd, hnCF⟩ := hok
  set st := sr2h2qcfwSt p.cap p.it j with hst
  have hrd : σm (p.MS + j) = (p.mm j : ℤ) := by
    rw [hfr _ (by omega) (by omega)]; exact mMS j hj
  unfold sr2h2qcfwRound
  light_set (p.mm j : ℤ) using sr2h2qcfwL, hrd
  rw [sr2h2qcfw_L14]
  have hS1 : sr2h2qcfwSt p.cap p.it (j + 1) = sr2h2qcfkfStep p.cap st (p.lw j 0, p.mm j) := rfl
  have hbd := sr2h2qcfw_st_bound p.cap p.mm p.it (fun _ => rfl) j
  light_if hp hn : ((0 : ℕ) : ℤ) < (p.mm j : ℤ) using sr2h2qcfwL
  · have hmj : 0 < p.mm j := by exact_mod_cast hp
    have hrw : ∀ i : Fin 4, σm (p.LY + 6 * j + 1 + i.val) = (p.lw j i : ℤ) := fun i => by
      have := i.isLt
      rw [hfr _ (by omega) (by omega)]; exact mLW j hj i
    have r0 : σm (((p.LY : ℤ) + (j : ℤ) * 6 + 1).toNat) = (p.lw j 0 : ℤ) := by
      have : ((p.LY : ℤ) + (j : ℤ) * 6 + 1).toNat = p.LY + 6 * j + 1 + (0 : Fin 4).val := by
        simp; omega
      rw [this]; exact hrw 0
    have hw0 := hwd j hj 0
    light_set ((p.lw j 0 + 1 : ℕ) : ℤ) using sr2h2qcfwL, r0
    rw [sr2h2qcfw_L15]
    have hbd1 := hnC (j + 1) hj
    have hbd0 := hnC j hj.le
    rw [← hst] at hbd hbd0
    have hSt : sr2h2qcfwSt p.cap p.it (j + 1) =
        sr2h2qcfkfAdd p.cap (sr2h2qcfkfNew st (p.lw j 0)) (p.mm j) := by
      rw [hS1]; unfold sr2h2qcfkfStep; rw [if_neg (by simp; omega)]
    have hNl : (sr2h2qcfkfNew st (p.lw j 0)).out.length ≤ (sr2h2qcfwSt p.cap p.it (j + 1)).out.length := by
      rw [hSt]; unfold sr2h2qcfkfAdd; split_ifs <;> simp
    have hN := sr2h2qcfw_new_ends (lim := lim) (P := P) (d := d) (MS := p.MS) (LY := p.LY)
      (nL := p.nL) (cap := p.cap) (CS := p.CS) (LO := p.LO) (HD := p.HD) (j := j)
      (la := sr2h2qcfwLa p.mm j) (m := p.mm j) (bj := p.lw j 0) (st := st) (μ := σm) hsw h100 hSC
      (by omega) (by omega)
    light_piece hN with σ1 ⟨hl1, hS1', hf1⟩
    obtain ⟨σl1, σm1⟩ := σ1
    dsimp only at hl1 hS1' hf1
    subst hl1
    set N := sr2h2qcfkfNew st (p.lw j 0) with hN
    have hla1 := sr2h2qcfw_la_mono p.mm (show j + 1 ≤ p.nL by omega)
    have hlaS : sr2h2qcfwLa p.mm (j + 1) = sr2h2qcfwLa p.mm j + 1 := by simp [sr2h2qcfwLa, hmj]
    have hlyl := sr2h2qcfw_ly_len p.mm p.lw j
    have hSL1 : SegN σm1 p.LO (sr2h2qcfwLy p.mm p.lw j) :=
      sr2h2qcfw_segN_congr hSL fun i hi => hf1 _ (by omega)
    have hw1 : ∀ i : Fin 4, σm1 (p.LY + 6 * j + 1 + i.val) = (p.lw j i : ℤ) := fun i => by
      have := i.isLt
      rw [hf1 _ (by omega)]; exact hrw i
    have hCp := sr2h2qcfw_copy_ends (lim := lim) (P := P) (d := d) (MS := p.MS) (LY := p.LY)
      (nL := p.nL) (cap := p.cap) (CS := p.CS) (LO := p.LO) (HD := p.HD) (j := j)
      (acc := N.acc) (c := N.c) (cur := N.cur) (pos := N.out.length) (la := sr2h2qcfwLa p.mm j)
      (nb := (N.acc / p.cap + 1) * p.cap) (m := p.mm j) (b := p.lw j 0 + 1)
      (ly := sr2h2qcfwLy p.mm p.lw j) (μ := σm1) (p.lw j) hsw h100 hSL1 hlyl hw1
      (by omega) (by omega) (by omega) (fun i => by have := hwd j hj i; omega) (by omega)
    light_piece hCp with σ2 ⟨hl2, hS2, hf2⟩
    obtain ⟨σl2, σm2⟩ := σ2
    dsimp only at hl2 hS2 hf2
    subst hl2
    have hsum : ∑ i ∈ Finset.range (j + 1), p.mm i ≤ ∑ i ∈ Finset.range p.nL, p.mm i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have hbd' := sr2h2qcfw_st_bound p.cap p.mm p.it (fun _ => rfl) (j + 1)
    have hAd : (sr2h2qcfkfAdd p.cap N (p.mm j)).acc = N.acc + p.mm j := by
      unfold sr2h2qcfkfAdd; split_ifs <;> rfl
    rw [hSt, hAd] at hbd'
    have hNc : N.c ≤ st.c := by
      rw [hN]; unfold sr2h2qcfkfNew; split_ifs <;> simp
    have hS2C : SegN σm2 p.CS N.out :=
      sr2h2qcfw_segN_congr hS1' fun i hi => hf2 _ (by omega)
    have hAdd := sr2h2qcfw_add_ends (lim := lim) (P := P) (d := d) (MS := p.MS) (LY := p.LY)
      (nL := p.nL) (cap := p.cap) (CS := p.CS) (LO := p.LO) (HD := p.HD) (j := j)
      (la := sr2h2qcfwLa p.mm j + 1) (m := p.mm j) (b := p.lw j 0 + 1) (st := N) (μ := σm2)
      hsw h100 hcap hmj hS2C (by rw [← hSt]; exact le_trans (Nat.add_le_add_left hbd1 _) spCS) (by rw [← hSt]; omega)
    have hNge : st.out.length ≤ N.out.length := by
      rw [hN]; unfold sr2h2qcfkfNew; split_ifs <;> simp
    light_piece hAdd using hSt, hNge with σ3 ⟨hl3, hS3, hf3⟩
    obtain ⟨σl3, σm3⟩ := σ3
    dsimp only at hl3 hS3 hf3
    subst hl3
    rw [← hSt] at hS3 hf3
    light_skip
    refine ⟨?_, p.mm j, p.lw j 0 + 1, ?_, ?_, ?_, ?_⟩
    · simp [frame, sr2h2qcfwL]
    · rw [update_frame_setLocal, hlaS, hSt]
      simp [sr2h2qcfwL, setLocal]
    · exact hS3
    · have : sr2h2qcfwLy p.mm p.lw (j + 1) =
          sr2h2qcfwLy p.mm p.lw j ++ [p.lw j 0, p.lw j 1, p.lw j 2, p.lw j 3] := by
        simp [sr2h2qcfwLy, hmj]
      rw [this]
      exact sr2h2qcfw_segN_congr hS2 fun i hi => hf3 _ (by simp at hi; omega)
    · intro a ha1 ha2
      show σm3 a = p.μ0 a
      rw [hf3 a (by omega), hf2 a (by omega), hf1 a (by omega)]
      exact hfr a ha1 ha2
  · have hz : p.mm j = 0 := by omega
    light_skip
    have hS1' : sr2h2qcfwSt p.cap p.it (j + 1) = st := by
      rw [hS1]; unfold sr2h2qcfkfStep; simp [hz]
    have hLa : sr2h2qcfwLa p.mm (j + 1) = sr2h2qcfwLa p.mm j := by simp [sr2h2qcfwLa, hz]
    have hLy : sr2h2qcfwLy p.mm p.lw (j + 1) = sr2h2qcfwLy p.mm p.lw j := by
      simp [sr2h2qcfwLy, hz]
    refine ⟨by simp [frame, sr2h2qcfwL], p.mm j, b0, ?_, ?_, ?_, hfr⟩
    · rw [hS1', hLa, update_frame_setLocal]
      simp [sr2h2qcfwL, setLocal]
    · rw [hS1']; exact hSC
    · rw [hLy]; exact hSL


/-- The time of the walk. -/
def sr2h2qcfwT (nL n : ℕ) : ℕ := 340 * nL + 45 * n + 400

theorem sr2h2qcfw_out_mono (cap : ℕ) (it : ℕ → ℕ × ℕ) (j : ℕ) :
    (sr2h2qcfwSt cap it j).out.length ≤ (sr2h2qcfwSt cap it (j + 1)).out.length := by
  show _ ≤ (sr2h2qcfkfStep cap (sr2h2qcfwSt cap it j) (it j)).out.length
  unfold sr2h2qcfkfStep
  split_ifs
  · exact le_rfl
  · unfold sr2h2qcfkfAdd sr2h2qcfkfNew
    split_ifs <;> simp

theorem sr2h2qcfw_sum_time (cap : ℕ) (it : ℕ → ℕ × ℕ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (320 + 45 * ((sr2h2qcfwSt cap it (j + 1)).out.length -
        (sr2h2qcfwSt cap it j).out.length)) = 320 * n + 45 * (sr2h2qcfwSt cap it n).out.length := by
  induction n with
  | zero => simp [sr2h2qcfwSt]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := sr2h2qcfw_out_mono cap it n
    have e : 45 * ((sr2h2qcfwSt cap it (n + 1)).out.length - (sr2h2qcfwSt cap it n).out.length) =
        45 * (sr2h2qcfwSt cap it (n + 1)).out.length - 45 * (sr2h2qcfwSt cap it n).out.length := by
      rw [← Nat.mul_sub]
    omega

set_option maxHeartbeats 8000000 in
/-- **The walk.** -/
theorem sr2h2qcfw_meets (p : Sr2h2qcfwP lim) (hok : p.Ok) {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfwBody) (hHD : p.HD + 2 ≤ lim.space)
    (hd1 : p.HD + 2 ≤ p.CS ∨ p.CS + p.nC ≤ p.HD) (hd2 : p.HD + 2 ≤ p.LO ∨ p.LO + 4 * p.nA ≤ p.HD) :
    Meets lim P pi d [(p.MS : ℤ), p.LY, p.nL, p.cap, p.CS, p.LO, p.HD] p.μ0
      (sr2h2qcfwT p.nL (sr2h2qcfwSt p.cap p.it p.nL).out.length) fun r μ' =>
      r = 0 ∧ SegN μ' p.CS (sr2h2qcfkfFold p.cap ((List.range p.nL).map p.it)) ∧
        SegN μ' p.LO (sr2h2qcfwLy p.mm p.lw p.nL) ∧
        μ' p.HD = ((sr2h2qcfkfFold p.cap ((List.range p.nL).map p.it)).length : ℤ) ∧
        μ' (p.HD + 1) = (sr2h2qcfwLa p.mm p.nL : ℤ) ∧
        ∀ a, (a < p.CS ∨ p.CS + p.nC ≤ a) → (a < p.LO ∨ p.LO + 4 * p.nA ≤ a) → a ≠ p.HD →
          a ≠ p.HD + 1 → μ' a = p.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfwBody sr2h2qcfwT
  have hok' := hok
  obtain ⟨hsw, h100, hcap, mMS, mLW, spMS, spLY, spCS, spLO, d1, d2, d3, d4, d5, d6, hnC, hnA,
    hW, hwd, hnCF⟩ := hok'
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  light_set (p.cap : ℤ)
  have hloop : Ends lim P d (Stmt.for 7 (v 2) sr2h2qcfwRound)
      ⟨frame (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
        [(p.MS : ℤ), p.LY, p.nL, p.cap, p.CS, p.LO, p.HD] 8 ((0 : ℕ) : ℤ)) 9 ((0 : ℕ) : ℤ))
        10 ((0 : ℕ) : ℤ)) 11 ((0 : ℕ) : ℤ)) 12 ((0 : ℕ) : ℤ)) 13 (p.cap : ℤ)), p.μ0⟩
      (330 * p.nL + 45 * (sr2h2qcfwSt p.cap p.it p.nL).out.length + 10)
      (fun σ => p.I p.nL σ ∧ σ.loc 7 = p.nL) := by
    refine sr2h2qcfkl_forVar (fun j σ => p.I j σ) p.nL
      (fun j => 320 + 45 * ((sr2h2qcfwSt p.cap p.it (j + 1)).out.length -
        (sr2h2qcfwSt p.cap p.it j).out.length)) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · have e : ∑ j ∈ Finset.range p.nL, ((v 2).cost + (320 + 45 * ((sr2h2qcfwSt p.cap p.it (j + 1)).out.length -
          (sr2h2qcfwSt p.cap p.it j).out.length)) + 7) =
          ∑ j ∈ Finset.range p.nL, (8 + (320 + 45 * ((sr2h2qcfwSt p.cap p.it (j + 1)).out.length -
          (sr2h2qcfwSt p.cap p.it j).out.length))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Expr.cost]; omega
      rw [e, Finset.sum_add_distrib, sr2h2qcfw_sum_time]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨0, 0, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      · simp only [update_frame_setLocal, sr2h2qcfwL, sr2h2qcfwSt, sr2h2qcfwLa, setLocal]
        simp
        exact (frame_append_zeros _ 2).symm
      · simp only [sr2h2qcfwSt]; intro i hi; simp at hi
      · simp only [sr2h2qcfwLy]; intro i hi; simp at hi
    · rintro j σ hj _ hI
      exact sr2h2qcfw_round_ends p hok hj hI
    · rintro σ h7 hI
      exact ⟨hI, h7⟩
    · rintro j σ hj h7 hI
      obtain ⟨m0, b0, hl, -⟩ := hI
      have h2 : σ.loc 2 = (p.nL : ℤ) := by rw [hl]; simp [sr2h2qcfwL, frame]
      simp [Expr.Safe, Expr.val, h2]
  light_piece hloop with σ ⟨hI, h7⟩
  obtain ⟨m0, b0, hl, hSC, hSL, hfr⟩ := hI
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hSC hSL hfr h7
  subst hl
  rw [sr2h2qcfw_fold_eq]
  set st := sr2h2qcfwSt p.cap p.it p.nL with hst
  have hbdn := hnC p.nL le_rfl
  rw [← hst] at hbdn
  have hLa := hnA
  have hbd := sr2h2qcfw_st_bound p.cap p.mm p.it (fun _ => rfl) p.nL
  rw [← hst] at hbd
  have hlyl := sr2h2qcfw_ly_len p.mm p.lw p.nL
  light_if hz hnz : ((st.cur : ℕ) : ℤ) = ((0 : ℕ) : ℤ) using sr2h2qcfwL
  · have hz' : st.cur = 0 := by exact_mod_cast hz
    simp only [hz', if_true, List.append_nil]
    have hH1 : ((p.HD : ℤ) + 1).toNat = p.HD + 1 := by omega
    have hlaw : (sr2h2qcfwLa p.mm p.nL : ℤ) ≤ lim.word := by omega
    light_store p.HD ((st.out.length : ℕ) : ℤ) using sr2h2qcfwL
    light_store (p.HD + 1) ((sr2h2qcfwLa p.mm p.nL : ℕ) : ℤ) using sr2h2qcfwL, hH1
    light_set ((0 : ℕ) : ℤ)
    refine ⟨rfl, ?_, ?_, ?_, ?_, fun a ha1 ha2 ha3 ha4 => ?_⟩
    · exact sr2h2qcfw_segN_congr hSC fun i hi => by
        simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]
    · exact sr2h2qcfw_segN_congr hSL fun i hi => by
        simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp only [Function.update_apply]; rw [if_neg ha4, if_neg ha3]; exact hfr a ha1 ha2
  · have hz' : st.cur ≠ 0 := by intro h; apply hnz; rw [h]
    simp only [hz', if_false]
    have hp : ((p.CS : ℤ) + (st.out.length : ℤ)).toNat = p.CS + st.out.length := by omega
    have hH1 : ((p.HD : ℤ) + 1).toNat = p.HD + 1 := by omega
    have hlaw : (sr2h2qcfwLa p.mm p.nL : ℤ) ≤ lim.word := by omega
    have hFl : st.out.length + 1 ≤ p.nC := by
      have := hnCF; simpa [hz'] using this
    light_store (p.CS + st.out.length) (st.c : ℤ) using sr2h2qcfwL, hp
    light_set ((st.out.length + 1 : ℕ) : ℤ) using sr2h2qcfwL
    light_store p.HD ((st.out.length + 1 : ℕ) : ℤ) using sr2h2qcfwL
    light_store (p.HD + 1) ((sr2h2qcfwLa p.mm p.nL : ℕ) : ℤ) using sr2h2qcfwL, hH1
    light_set ((0 : ℕ) : ℤ)
    refine ⟨rfl, ?_, ?_, ?_, ?_, fun a ha1 ha2 ha3 ha4 => ?_⟩
    · refine sr2h2qcfw_segN_congr (hSC.snoc st.c) fun i hi => ?_
      simp only [List.length_append, List.length_singleton] at hi
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    · refine sr2h2qcfw_segN_congr hSL fun i hi => ?_
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · simp only [Function.update_apply, List.length_append, List.length_singleton]
      simp
    · simp only [Function.update_apply]
      simp
    · simp only [Function.update_apply]
      rw [if_neg ha4, if_neg ha3, if_neg (by omega)]
      exact hfr a ha1 ha2

end Frag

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
# Hub planner core, stage F, part K: the pure bucket pipeline (`ModSr2Hub2PlanQCoreFRamKPipe`)

Prefix `sr2h2qcfkp`. List-level semantics of the mass pass: the cell entries of chunk `c` in row
order (counting sort by chunk), and the merge of adjacent entries of one row (one layer, summed mass).
`sr2h2qcfkp_merge_flat`: the merged bucket of chunk `c` is the list of the layers with positive mass.
-/

namespace APSPResearch.Modular.SharedRows

/-- Merging adjacent entries of one row, with the current group `cur`. -/
def sr2h2qcfkpMergeG (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | p :: t => if p.1 = cur.1 then sr2h2qcfkpMergeG (cur.1, cur.2 + p.2) t
    else cur :: sr2h2qcfkpMergeG p t

/-- Merging adjacent entries of one row. -/
def sr2h2qcfkpMerge : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: t => sr2h2qcfkpMergeG p t

/-- The entries of blocks `(i, masses)`. -/
def sr2h2qcfkpFlat (B : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  B.flatMap fun b => b.2.map fun m => (b.1, m)

/-- One entry per nonempty block, with the summed mass. -/
def sr2h2qcfkpSumm (B : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  (B.filter fun b => b.2 ≠ []).map fun b => (b.1, b.2.sum)

theorem sr2h2qcfkp_mergeG_blocks : ∀ (B : List (ℕ × List ℕ)) (i s0 : ℕ) (ms : List ℕ),
    (B.map Prod.fst).Pairwise (· < ·) → (∀ b ∈ B, i < b.1) →
    sr2h2qcfkpMergeG (i, s0) (ms.map (fun m => (i, m)) ++ sr2h2qcfkpFlat B) =
      (i, s0 + ms.sum) :: sr2h2qcfkpSumm B := by
  intro B
  induction B with
  | nil =>
    intro i s0 ms _ _
    induction ms generalizing s0 with
    | nil => simp [sr2h2qcfkpFlat, sr2h2qcfkpSumm, sr2h2qcfkpMergeG]
    | cons m t ih =>
      simp only [List.map_cons, List.cons_append, sr2h2qcfkpMergeG, if_true, List.sum_cons]
      rw [ih]; simp [Nat.add_assoc]
  | cons b B ih =>
    intro i s0 ms hs hi
    induction ms generalizing s0 with
    | cons m t ihm =>
      simp only [List.map_cons, List.cons_append, sr2h2qcfkpMergeG, if_true, List.sum_cons]
      rw [ihm]; simp [Nat.add_assoc]
    | nil =>
      obtain ⟨b1, ms1⟩ := b
      have hib : i < b1 := hi _ List.mem_cons_self
      have hs' : (B.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.1 hs).2
      have hb : ∀ b' ∈ B, b1 < b'.1 := fun b' hb' => (List.pairwise_cons.1 hs).1 _ (List.mem_map.2 ⟨b', hb', rfl⟩)
      cases ms1 with
      | nil =>
        simp only [sr2h2qcfkpFlat, sr2h2qcfkpSumm, List.flatMap_cons, List.map_nil, List.nil_append,
          List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
          List.map_nil] at *
        have := ih i s0 [] hs' (fun b' hb' => hi b' (List.mem_cons_of_mem _ hb'))
        simpa [sr2h2qcfkpFlat, sr2h2qcfkpSumm] using this
      | cons m t =>
        have := ih b1 m t hs' hb
        simp only [sr2h2qcfkpFlat, sr2h2qcfkpSumm, List.flatMap_cons, List.map_cons,
          List.nil_append, List.filter_cons, ne_eq, reduceCtorEq, not_false_eq_true, decide_true,
          if_true, List.sum_nil, List.map_nil, List.append_nil]
        rw [List.cons_append, sr2h2qcfkpMergeG, if_neg (by simp; omega)]
        simp only [sr2h2qcfkpFlat, sr2h2qcfkpSumm] at this
        rw [this]
        simp [Nat.add_comm]

theorem sr2h2qcfkp_merge_flat : ∀ (B : List (ℕ × List ℕ)), (B.map Prod.fst).Pairwise (· < ·) →
    sr2h2qcfkpMerge (sr2h2qcfkpFlat B) = sr2h2qcfkpSumm B
  | [], _ => by simp [sr2h2qcfkpMerge, sr2h2qcfkpFlat, sr2h2qcfkpSumm]
  | (b1, ms) :: B, hs => by
    have hs' : (B.map Prod.fst).Pairwise (· < ·) := (List.pairwise_cons.1 hs).2
    have hb : ∀ b' ∈ B, b1 < b'.1 := fun b' hb' =>
      (List.pairwise_cons.1 hs).1 _ (List.mem_map.2 ⟨b', hb', rfl⟩)
    cases ms with
    | nil =>
      have := sr2h2qcfkp_merge_flat B hs'
      simpa [sr2h2qcfkpFlat, sr2h2qcfkpSumm] using this
    | cons m t =>
      have := sr2h2qcfkp_mergeG_blocks B b1 m t hs' hb
      simp only [sr2h2qcfkpFlat, sr2h2qcfkpSumm, List.flatMap_cons, List.map_cons,
        List.cons_append, sr2h2qcfkpMerge] at this ⊢
      rw [this]
      simp [List.filter_cons]

/-- The entries of the cells of chunk `c`, row by row (the counting sort's bucket). -/
def sr2h2qcfkpBucket (cellsC : ℕ → List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  sr2h2qcfkpFlat ((List.range n).map fun i => (i, cellsC i))

/-- **The merged bucket is the list of the layers with positive mass** (row, mass). -/
theorem sr2h2qcfkp_merge_bucket (cellsC : ℕ → List ℕ) (n : ℕ)
    (hpos : ∀ i < n, ∀ m ∈ cellsC i, 0 < m) :
    sr2h2qcfkpMerge (sr2h2qcfkpBucket cellsC n) =
      ((List.range n).map fun i => (i, (cellsC i).sum)).filter fun y => 0 < y.2 := by
  unfold sr2h2qcfkpBucket
  rw [sr2h2qcfkp_merge_flat]
  · unfold sr2h2qcfkpSumm
    simp only [List.filter_map, List.map_map]
    have : ∀ i ∈ List.range n, (decide (cellsC i ≠ []) = decide (0 < (cellsC i).sum)) := by
      intro i hi
      have hi' := List.mem_range.1 hi
      cases h : cellsC i with
      | nil => simp
      | cons m t =>
        have := hpos i hi' m (by rw [h]; exact List.mem_cons_self)
        simp; omega
    have hf : List.filter ((fun b : ℕ × List ℕ => decide (b.2 ≠ [])) ∘ fun i => (i, cellsC i))
        (List.range n) = List.filter ((fun y : ℕ × ℕ => decide (0 < y.2)) ∘
          fun i => (i, (cellsC i).sum)) (List.range n) :=
      List.filter_congr (fun i hi => by simpa using this i hi)
    rw [hf]
    rfl
  · rw [List.map_map]
    have : (Function.comp Prod.fst fun i => (i, cellsC i)) = id := rfl
    rw [this, List.map_id]
    exact List.pairwise_lt_range

theorem sr2h2qcfkp_mem_ch_iff {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (b c : ℕ)
    (hb : 0 < b) (j : α) : j ∈ sr2hpcCh l b c ↔ j ∈ l ∧ l.idxOf j / b = c := by
  rw [sr2hpc_mem_ch_iff]
  constructor
  · rintro ⟨i, h1, h2, h3, rfl⟩
    refine ⟨List.getElem_mem h3, ?_⟩
    rw [hl.idxOf_getElem i h3]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  · rintro ⟨hj, hc⟩
    have hlt : l.idxOf j < l.length := List.idxOf_lt_length_of_mem hj
    refine ⟨l.idxOf j, ?_, ?_, hlt, List.getElem_idxOf hlt⟩
    · rw [← hc]; exact Nat.div_mul_le_self _ _
    · rw [← hc]
      have := Nat.lt_div_mul_add (a := l.idxOf j) hb
      linarith [Nat.mul_comm (l.idxOf j / b) b]

theorem sr2h2qcfkp_sum_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = ((l.filter fun a => p a && decide (0 < f a)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : p a = true
    · by_cases hf : 0 < f a
      · simp [List.filter_cons, hp, hf, ih]
      · have : f a = 0 := by omega
        simp [List.filter_cons, hp, this, ih]
    · simp [List.filter_cons, hp, ih]

theorem sr2h2qcfkp_range_map {α β : Type*} (l : List α) (g : Option α → β) :
    (List.range l.length).map (fun i => g l[i]?) = l.map fun x => g (some x) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_eq_getElem (by simpa using h2)]

/-- **The merged bucket, as the items of the walk**: items `(block, mass)` of the layers with
positive mass, in row order. -/
theorem sr2h2qcfkp_items {α : Type*} (R : List α) (bk F : α → ℕ) (cellsC : ℕ → List ℕ)
    (hpos : ∀ i < R.length, ∀ m ∈ cellsC i, 0 < m)
    (hF : ∀ i (h : i < R.length), (cellsC i).sum = F R[i]) :
    (sr2h2qcfkpMerge (sr2h2qcfkpBucket cellsC R.length)).map
        (fun p => ((R[p.1]?.map bk).getD 0, p.2)) =
      (R.map fun x => (bk x, F x)).filter fun y => 0 < y.2 := by
  rw [sr2h2qcfkp_merge_bucket _ _ hpos]
  have hr : (List.range R.length).map (fun i => (i, (cellsC i).sum)) =
      (List.range R.length).map (fun i => (i, (R[i]?.map F).getD 0)) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    rw [hF i hi', List.getElem?_eq_getElem hi']
    rfl
  rw [hr]
  have hg := sr2h2qcfkp_range_map R (fun o => ((o.map bk).getD 0, (o.map F).getD 0))
  have e1 : (List.range R.length).map ((fun p : ℕ × ℕ => ((R[p.1]?.map bk).getD 0, p.2)) ∘
      fun i => (i, (R[i]?.map F).getD 0)) = R.map fun x => (bk x, F x) :=
    Eq.trans (by rfl) (hg.trans (by simp))
  rw [← e1]
  simp only [List.filter_map, List.map_map]
  rfl

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The nonempty cells of key `(v, s)`: the names `j` (ascending) with `sub j = s`, with their sizes. -/
noncomputable def sr2h2qcfkpCells (v : Fin E.x.n) (s : Fin nSub) : List (Fin E.x.n × ℕ) :=
  ((List.finRange E.x.n).filter fun j =>
    decide (sub j = s ∧ ((rootInstOfListInst E.x E.w).L v j).Nonempty)).map fun j =>
      (j, ((rootInstOfListInst E.x E.w).L v j).card)

/-- The cell sizes of row `x` that fall into column chunk `c` (the chunk of `j` is the index of `j`
among the columns of `τ`, divided by the chunk size). -/
noncomputable def sr2h2qcfkpCellsC (τ c : ℕ)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : List ℕ :=
  ((sr2h2qcfkpCells E sub x.2.1 x.2.2).filter fun p =>
    decide ((sr2hpcCols E sub Fr lab τ).idxOf p.1 / sr2hpcBC (sr2hpcParT E lab τ) = c)).map
      Prod.snd

theorem sr2h2qcfkp_cellsC_pos (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    ∀ m ∈ sr2h2qcfkpCellsC E sub Fr lab τ c x, 0 < m := by
  intro m hm
  unfold sr2h2qcfkpCellsC sr2h2qcfkpCells at hm
  simp only [List.filter_map, List.map_map, List.mem_map, List.mem_filter, Function.comp,
    decide_eq_true_eq] at hm
  obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hm
  exact Finset.card_pos.2 hj1.2.2

theorem sr2h2qcfkp_mass_eq (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) (hb : 0 < sr2hpcBC (sr2hpcParT E lab τ)) :
    sr2hp2cMass E sub Fr lab τ c x = (sr2h2qcfkpCellsC E sub Fr lab τ c x).sum := by
  set cols := sr2hpcCols E sub Fr lab τ with hcols
  set bC := sr2hpcBC (sr2hpcParT E lab τ) with hbC
  have hnd : cols.Nodup := sr2hpc_cols_nodup E sub Fr lab τ
  unfold sr2hp2cMass sr2hp2cColCh sr2h2qcfkpCellsC sr2h2qcfkpCells
  rw [← hcols, ← hbC, sr2h2qcfkp_sum_zero]
  simp only [List.filter_map, List.map_map, List.filter_filter]
  have hcol : ∀ a : Fin E.x.n, (sub a = x.2.2 ∧ ((rootInstOfListInst E.x E.w).L x.2.1 a).Nonempty) →
      a ∈ cols := by
    intro a ha
    rw [hcols]
    unfold sr2hpcCols
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    rw [List.any_eq_true]
    exact ⟨x, hx, by unfold sr2hpcEn; simpa using ha⟩
  have nd1 : ((sr2hpcCh cols bC c).filter fun a =>
      decide (sub a = x.2.2) && decide (0 < ((rootInstOfListInst E.x E.w).L x.2.1 a).card)).Nodup :=
    ((sr2hpc_ch_nodup hnd bC c).filter _)
  have nd2 : ((List.finRange E.x.n).filter fun a =>
      ((fun p : Fin E.x.n × ℕ => decide (List.idxOf p.1 cols / bC = c)) ∘ fun j =>
        (j, ((rootInstOfListInst E.x E.w).L x.2.1 j).card)) a &&
      decide (sub a = x.2.2 ∧ ((rootInstOfListInst E.x E.w).L x.2.1 a).Nonempty)).Nodup :=
    ((List.nodup_finRange _).filter _)
  have hperm := (List.perm_ext_iff_of_nodup nd1 nd2).2 (fun a => by
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Function.comp,
      sr2h2qcfkp_mem_ch_iff cols hnd bC c hb, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      exact ⟨h2, h3, Finset.card_pos.1 h4⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨hcol a ⟨h3, h4⟩, h2⟩, h3, Finset.card_pos.2 h4⟩)
  exact (hperm.map _).sum_eq
/-- **The pipeline's output is the counts of the packed rows**: the walk run over the merged
bucket (items `(block, mass)` of the layers with positive mass) gives `sr2h2qcfkCs`. -/
theorem sr2h2qcfkp_cs_pipe (τ c : ℕ)
    (hs : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).Pairwise (· ≤ ·))
    (hb : 0 < sr2hpcBC (sr2hpcParT E lab τ)) :
    sr2h2qcfkCs E sub Fr lab τ c =
      sr2h2qcfkfFold (sr2hp2cCap E (sr2hpcParT E lab τ))
        ((sr2h2qcfkpMerge (sr2h2qcfkpBucket
          (fun i => (((sr2hpcRows E sub Fr lab τ)[i]?).map
            (sr2h2qcfkpCellsC E sub Fr lab τ c)).getD [])
          (sr2hpcRows E sub Fr lab τ).length)).map
          (fun p => ((((sr2hpcRows E sub Fr lab τ)[p.1]?).map fun x => x.1.1.val).getD 0, p.2))) := by
  rw [sr2h2qcfkf_cs_geo E sub Fr lab τ c hs]
  have hit := sr2h2qcfkp_items (sr2hpcRows E sub Fr lab τ) (fun x => x.1.1.val)
    (sr2hp2cMass E sub Fr lab τ c)
    (fun i => (((sr2hpcRows E sub Fr lab τ)[i]?).map
      (sr2h2qcfkpCellsC E sub Fr lab τ c)).getD [])
    (fun i hi m hm => by
      rw [List.getElem?_eq_getElem hi] at hm
      exact sr2h2qcfkp_cellsC_pos E sub Fr lab τ c _ m hm)
    (fun i hi => by
      rw [List.getElem?_eq_getElem hi]
      exact (sr2h2qcfkp_mass_eq E sub Fr lab τ c _ (List.getElem_mem hi) hb).symm)
  rw [hit]
  unfold sr2h2qcfkfFold
  rw [sr2h2qcfkf_foldl_filter]

end Geo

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
# Hub planner core, stage F, part K: the packed-row records (`ModSr2Hub2PlanQCoreFRamKPrw`)

Prefix `sr2h2qcfkw`. Args `[0 CS, 1 nCs, 2 LO, 3 PRW, 4 lb]`, locals `5 = r`, `6 = lay`, `7 = v`, `8 = cnt`.
`CS[r]` = number of layers of packed row `r` (`nCs` rows), the layers at `LO` are 4-word records whose
word 0 is `R.1` (the block). Writes the record `(v, lb + pre r, CS[r])` at `PRW + 3 r`, where `v` is
the block of the first layer of the row (an empty row inherits the block of the previous row).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The packed-row records. -/
def sr2h2qcfkwBody : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 0) ;;
  Stmt.for 5 (v 1)
    (.set 8 (M (v 0 +' v 5)) ;;
      .ite (k 0 <' v 8) (.set 7 (M (v 2 +' v 6 *' k 4))) .skip ;;
      .store (v 3 +' v 5 *' k 3) (v 7) ;;
      .store (v 3 +' v 5 *' k 3 +' k 1) (v 4 +' v 6) ;;
      .store (v 3 +' v 5 *' k 3 +' k 2) (v 8) ;;
      .set 6 (v 6 +' v 8)) ;;
  .set 0 (k 0)

/-- The block of the open row after `r` rows. -/
def sr2h2qcfkwV (Cs : List ℕ) (vl : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if 0 < Cs.getD r 0 then vl (Cs.take r).sum else sr2h2qcfkwV Cs vl r

theorem sr2h2qcfkw_pre_succ (Cs : List ℕ) (r : ℕ) (hr : r < Cs.length) :
    (Cs.take (r + 1)).sum = (Cs.take r).sum + Cs.getD r 0 := by
  rw [List.sum_take_succ _ _ hr, List.getD_eq_getElem _ _ hr]

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The packed-row records.** -/
theorem sr2h2qcfkw_meets {CS nCs LO PRW lb : ℕ} (Cs : List ℕ) (hlen : Cs.length = nCs) (vl : ℕ → ℕ)
    {μ0 : ℕ → ℤ} {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkwBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hCS : SegN μ0 CS Cs)
    (hLO : ∀ t < Cs.sum, μ0 (LO + 4 * t) = (vl t : ℕ)) (hvl : ∀ t < Cs.sum, (vl t : ℤ) ≤ lim.word)
    (hspC : CS + nCs ≤ lim.space) (hspL : LO + 4 * Cs.sum ≤ lim.space)
    (hspP : PRW + 3 * nCs ≤ lim.space)
    (hdC : PRW + 3 * nCs ≤ CS ∨ CS + nCs ≤ PRW) (hdL : PRW + 3 * nCs ≤ LO ∨ LO + 4 * Cs.sum ≤ PRW)
    (hw : nCs + lb + Cs.sum + 7 ≤ lim.word) :
    Meets lim P pi d [(CS : ℤ), nCs, LO, PRW, lb] μ0 (110 * nCs + 40) fun r μ' =>
      r = 0 ∧ (∀ i < nCs, μ' (PRW + 3 * i) = ((sr2h2qcfkwV Cs vl (i + 1) : ℕ) : ℤ) ∧
        μ' (PRW + 3 * i + 1) = ((lb + (Cs.take i).sum : ℕ) : ℤ) ∧
        μ' (PRW + 3 * i + 2) = ((Cs.getD i 0 : ℕ) : ℤ)) ∧
        ∀ a, (a < PRW ∨ PRW + 3 * nCs ≤ a) → μ' a = μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkwBody
  have hst : frame (setLocal (setLocal [(CS : ℤ), nCs, LO, PRW, lb] 6 ((0 : ℕ) : ℤ)) 7 ((0 : ℕ) : ℤ)) =
      frame [(CS : ℤ), nCs, LO, PRW, lb, 0, 0, 0, 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 9
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  rw [hst]
  subst hlen
  have hloop : Ends lim P d (Stmt.for 5 (v 1)
    (.set 8 (M (v 0 +' v 5)) ;;
      .ite (k 0 <' v 8) (.set 7 (M (v 2 +' v 6 *' k 4))) .skip ;;
      .store (v 3 +' v 5 *' k 3) (v 7) ;;
      .store (v 3 +' v 5 *' k 3 +' k 1) (v 4 +' v 6) ;;
      .store (v 3 +' v 5 *' k 3 +' k 2) (v 8) ;;
      .set 6 (v 6 +' v 8)))
      ⟨frame [(CS : ℤ), Cs.length, LO, PRW, lb, 0, 0, 0, 0], μ0⟩ (110 * Cs.length + 30)
      (fun σ => (∃ c8 : ℤ, σ.loc = frame [(CS : ℤ), Cs.length, LO, PRW, lb, Cs.length,
          Cs.sum, sr2h2qcfkwV Cs vl Cs.length, c8]) ∧
        (∀ i < Cs.length, σ.mem (PRW + 3 * i) = ((sr2h2qcfkwV Cs vl (i + 1) : ℕ) : ℤ) ∧
          σ.mem (PRW + 3 * i + 1) = ((lb + (Cs.take i).sum : ℕ) : ℤ) ∧
          σ.mem (PRW + 3 * i + 2) = ((Cs.getD i 0 : ℕ) : ℤ)) ∧
        ∀ a, (a < PRW ∨ PRW + 3 * Cs.length ≤ a) → σ.mem a = μ0 a) := by
    refine sr2h2qcfkl_forVar (fun j σ => (∃ c8 : ℤ, σ.loc = frame [(CS : ℤ), Cs.length, LO, PRW, lb, j,
          ((Cs.take j).sum : ℕ), ((sr2h2qcfkwV Cs vl j : ℕ) : ℤ), c8]) ∧
        (∀ i < j, σ.mem (PRW + 3 * i) = ((sr2h2qcfkwV Cs vl (i + 1) : ℕ) : ℤ) ∧
          σ.mem (PRW + 3 * i + 1) = ((lb + (Cs.take i).sum : ℕ) : ℤ) ∧
          σ.mem (PRW + 3 * i + 2) = ((Cs.getD i 0 : ℕ) : ℤ)) ∧
        ∀ a, (a < PRW ∨ PRW + 3 * j ≤ a) → σ.mem a = μ0 a) Cs.length (fun _ => 100)
      ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨⟨0, ?_⟩, fun i hi => absurd hi (by omega), fun a _ => rfl⟩
      simp only [update_frame_setLocal, setLocal]
      simp [sr2h2qcfkwV]
    · rintro j σ hj h5 ⟨⟨c8, hl⟩, hr, hf⟩
      obtain ⟨σl, σm⟩ := σ
      dsimp only at hl hr hf h5
      subst hl
      have hjl : j < Cs.length := hj
      have hAj : σm (CS + j) = (Cs.getD j 0 : ℕ) := by
        rw [hf (CS + j) (by omega)]
        exact hCS.read hjl
      have hadr : ((CS : ℤ) + (j : ℤ)).toNat = CS + j := by omega
      have hr' : σm (((CS : ℤ) + (j : ℤ)).toNat) = (Cs.getD j 0 : ℕ) := by rw [hadr]; exact hAj
      have hpre := sr2h2qcfkw_pre_succ Cs j hjl
      have hsum : (Cs.take Cs.length).sum = Cs.sum := by simp
      have hmono := List.sum_take_add_sum_drop Cs (j + 1)
      obtain ⟨c, hc⟩ : ∃ c, Cs.getD j 0 = c := ⟨_, rfl⟩
      rw [hc] at hAj hr' hpre
      have hq : (0 : ℤ) ≤ (List.take j (List.map Nat.cast Cs)).sum := by
        rw [← List.map_take, ← Nat.cast_list_sum]; positivity
      have hcs : (((Cs.take j).sum : ℕ) : ℤ) = (List.take j (List.map Nat.cast Cs)).sum := by
        rw [← List.map_take, Nat.cast_list_sum]
      have hq1 : (0 : ℤ) ≤ (List.take (j + 1) (List.map Nat.cast Cs)).sum := by
        rw [← List.map_take, ← Nat.cast_list_sum]; positivity
      have hcs1 : (((Cs.take (j + 1)).sum : ℕ) : ℤ) = (List.take (j + 1) (List.map Nat.cast Cs)).sum := by
        rw [← List.map_take, Nat.cast_list_sum]
      light_set (c : ℤ) using hr'
      light_if h1 h2 : ((0 : ℕ) : ℤ) < (c : ℤ)
      · have hcp : 0 < c := by exact_mod_cast h1
        have hlt : (Cs.take j).sum < Cs.sum := by omega
        have hLj : σm (LO + 4 * (Cs.take j).sum) = (vl (Cs.take j).sum : ℕ) := by
          rw [hf (LO + 4 * (Cs.take j).sum) (by omega)]
          exact hLO _ hlt
        have hadr2 : ((LO : ℤ) + ((Cs.take j).sum : ℕ) * 4).toNat = LO + 4 * (Cs.take j).sum := by
          omega
        have hr2 : σm (((LO : ℤ) + ((Cs.take j).sum : ℕ) * 4).toNat) = (vl (Cs.take j).sum : ℕ) := by
          rw [hadr2]; exact hLj
        have hvj := hvl _ hlt
        have hr2' : σm (((LO : ℤ) + (List.take j (List.map Nat.cast Cs)).sum * 4).toNat) =
            (vl (Cs.take j).sum : ℕ) := by rw [← hcs]; exact hr2
        light_set ((vl (Cs.take j).sum : ℕ) : ℤ) using hr2, hr2'
        have hV : sr2h2qcfkwV Cs vl (j + 1) = vl (Cs.take j).sum := by
          show (if 0 < Cs.getD j 0 then vl (Cs.take j).sum else sr2h2qcfkwV Cs vl j) = _
          rw [if_pos (by rw [hc]; exact hcp)]
        rw [← hV]
        have ha0 : ((PRW : ℤ) + (j : ℤ) * 3).toNat = PRW + 3 * j := by omega
        have ha1 : ((PRW : ℤ) + (j : ℤ) * 3 + 1).toNat = PRW + 3 * j + 1 := by omega
        have ha2 : ((PRW : ℤ) + (j : ℤ) * 3 + 2).toNat = PRW + 3 * j + 2 := by omega
        have hlbw : (((lb + (Cs.take j).sum : ℕ)) : ℤ) ≤ lim.word := by omega
        light_store (PRW + 3 * j) ((sr2h2qcfkwV Cs vl (j + 1) : ℕ) : ℤ) using ha0
        light_store (PRW + 3 * j + 1) ((lb + (Cs.take j).sum : ℕ) : ℤ) using ha1
        light_store (PRW + 3 * j + 2) (c : ℤ) using ha2
        light_set (((Cs.take (j + 1)).sum : ℕ) : ℤ)
        refine ⟨?_, ⟨c, ?_⟩, ?_, ?_⟩
        · simp [frame, setLocal]
        · dsimp only
          rw [update_frame_setLocal]
          simp [setLocal]
        · intro i hi
          dsimp only
          by_cases hij : i = j
          · subst hij
            rw [hc]
            refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update_apply]
          · obtain ⟨h1, h2, h3⟩ := hr i (by omega)
            simp only [Function.update_apply]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact ⟨h1, h2, h3⟩
        · intro a ha
          dsimp only
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hf a (by omega)
      · have hcz : c = 0 := by
          have : ¬ (0 : ℤ) < c := fun h => h2 (by exact_mod_cast h)
          omega
        have hV : sr2h2qcfkwV Cs vl (j + 1) = sr2h2qcfkwV Cs vl j := by
          show (if 0 < Cs.getD j 0 then vl (Cs.take j).sum else sr2h2qcfkwV Cs vl j) = _
          rw [if_neg (by rw [hc]; omega)]
        rw [← hV]
        have ha0 : ((PRW : ℤ) + (j : ℤ) * 3).toNat = PRW + 3 * j := by omega
        have ha1 : ((PRW : ℤ) + (j : ℤ) * 3 + 1).toNat = PRW + 3 * j + 1 := by omega
        have ha2 : ((PRW : ℤ) + (j : ℤ) * 3 + 2).toNat = PRW + 3 * j + 2 := by omega
        have hlbw : (((lb + (Cs.take j).sum : ℕ)) : ℤ) ≤ lim.word := by omega
        light_store (PRW + 3 * j) ((sr2h2qcfkwV Cs vl (j + 1) : ℕ) : ℤ) using ha0
        light_store (PRW + 3 * j + 1) ((lb + (Cs.take j).sum : ℕ) : ℤ) using ha1
        light_store (PRW + 3 * j + 2) (c : ℤ) using ha2
        light_set (((Cs.take (j + 1)).sum : ℕ) : ℤ)
        refine ⟨?_, ⟨c, ?_⟩, ?_, ?_⟩
        · simp [frame, setLocal]
        · dsimp only
          rw [update_frame_setLocal]
          simp [setLocal]
        · intro i hi
          dsimp only
          by_cases hij : i = j
          · subst hij
            rw [hc]
            refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update_apply]
          · obtain ⟨h1, h2, h3⟩ := hr i (by omega)
            simp only [Function.update_apply]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact ⟨h1, h2, h3⟩
        · intro a ha
          dsimp only
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hf a (by omega)
    · rintro σ h5 ⟨⟨c8, hl⟩, hr, hf⟩
      refine ⟨⟨c8, ?_⟩, hr, fun a ha => hf a ha⟩
      rw [hl]; simp [List.take_length]
    · rintro j σ hj h5 ⟨⟨c8, hl⟩, hr, hf⟩
      have h1 : σ.loc 1 = (Cs.length : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨⟨c8, hl⟩, hr, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hr hf
  subst hl
  light_set ((0 : ℕ) : ℤ)
  exact ⟨by simp [setLocal], hr, hf⟩

end Run

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part K, pure math: cells lie in the tuple's columns (`ModSr2Hub2PlanQCoreFRamKM2`)

Prefix `sr2h2qcfkm2`. The bucket sort reads `CHK[j]` for the column `j` of every nonempty cell of every
row of `tau`; `Chk` writes only `cols tau`. `sr2h2qcfkm2_cells_in_cols`: every such `j` is in `cols tau`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2qcfkm2_cells_in_cols (τ : ℕ)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) (hx : x ∈ sr2hpcRows E sub Fr lab τ)
    (p : Fin E.x.n × ℕ) (hp : p ∈ sr2h2qcfkpCells E sub x.2.1 x.2.2) :
    p.1 ∈ sr2hpcCols E sub Fr lab τ := by
  unfold sr2h2qcfkpCells at hp
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := hp
  unfold sr2hpcCols
  rw [List.mem_filter]
  refine ⟨List.mem_finRange _, ?_⟩
  rw [List.any_eq_true]
  exact ⟨x, hx, by unfold sr2hpcEn; simpa using hj⟩

end Geo

end APSPResearch.Modular.SharedRows

end
end
