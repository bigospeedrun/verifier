import Submission.M100
import Submission.M128
import Submission.M133
import Submission.M141
import Submission.M142
import Submission.M143
import Submission.M145
import Submission.M4
import Submission.M87
import Submission.M89
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

-- STATUS: complete. `frontierH2Q3W_desc_done` compiles, no sorry; axioms: propext, Classical.choice, Quot.sound.

/-! ### merged from `FrontierH2_Q3_DictWordsZStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the stage `frontierH2Q3WT_tags`

`frontierH2Q3WT_tags_done : type_of% @frontierH2Q3WT_tags`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wzNeed (a b : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (a+b+60) (a+10) pars, cells := polyBound 24 5 pars, depth := 6 }

theorem h2q3wzNeed_poly (a b : ℕ) : PolyNeedN (h2q3wzNeed a b) := by
  have hP : ∀ pars : List ℕ, 1 ≤ (pars.map (·+1)).prod := fun pars => List.prod_pos (fun i hi => by obtain ⟨j,-,rfl⟩ := List.mem_map.mp hi; exact Nat.succ_pos j)
  refine ⟨a+b+60,a+10,fun pars => ⟨le_rfl,?_,?_⟩⟩
  · unfold polyBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right (hP pars) (by omega))
  · unfold polyBound
    show 6 ≤ _
    have h1 : 2^60 ≤ 2^(a+b+60) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ (pars.map (·+1)).prod^(a+10) := Nat.one_le_pow _ _ (hP pars)
    have : 2^60 ≤ 2^(a+b+60)*(pars.map (·+1)).prod^(a+10) := h1.trans (Nat.le_mul_of_pos_right _ h2)
    have : 6 ≤ 2^60 := by norm_num
    omega

theorem h2q3wz_cells {n s p len T mid W a b : ℕ} (hz : ZSz n s p len T mid W a b) (hg : (s*p)^4 ≤ n)
    (hl : len = (n+s-1)/s*(n*n)) :
    4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1) ≤ 2^24*n^5 := by
  have hn := hz.n1
  have hN : zNN len T ≤ 2^18*n^5 := by
    calc zNN len T = len*(T*2+1) := rfl
      _ ≤ n^3*(131073*n^2) := Nat.mul_le_mul hz.len hz.T
      _ = 131073*n^5 := by ring
      _ ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
  have hbb := (zsz_bb hz hg hl).trans (hz.len.trans (zsz_pw hn (by norm_num : 3 ≤ 5)))
  have h1 : 1 ≤ n^5 := Nat.one_le_pow _ _ hn
  have : 2*(2^18*n^5)+13+n^5 ≤ 2^24*n^5 := by nlinarith
  omega

theorem h2q3wz_stage (a b : ℕ) (hb : 0 < b) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3WIds ps) (H2Q3WTagsX a b ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := fun base => h2q3wzLib a b base
    entry := 0
    K := (2300000+2500*(a+b))*Cenv+1
    N := Nenv
    g := fun pars => (2300000+2500*(a+b))*l2LayEnv 2 pars+1
    need := h2q3wzNeed a b
    need_poly := h2q3wzNeed_poly a b
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan bb hbb mem live r fr hPre hOk
  obtain ⟨hE,hSet,hPow,hMark,hScan,hFin,hZero,hClog,hCeil,-,-⟩ := h2q3wzLib_get hInst
  obtain ⟨r₁,qw,rc,frc,wid,hHead,hfrc,hCat,hQw,hWid⟩ := hPre
  have hCat' := hCat
  have hHead' := hHead
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead'
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  obtain ⟨r₁c,pl,pr,nGood,cat,mat,rkL,rkR,hHeadC,hNG,hcatT,hmatF,hmatS,hmatle,hrkLT,hrkRT,hTl,hTr⟩ := hCat'
  obtain ⟨frC,hSegC,hSpanC,hfC1,hfC2,-⟩ := hHeadC
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hg4 : (x.s*x.p)^4 ≤ x.n := hIn.guard.2.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hWd : ((polyBound (a+b+60) (a+10) pars : ℕ) : ℤ) ≤ lim.word := hOk.word
  have hD : d+6 ≤ lim.depth := hOk.depth
  have hz := zx_sz a b x hp hn hs hFit
  have hlen : x.len = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wi_get_le pars 0
  have hword0 : 0 ≤ lim.word := le_trans (by positivity) hsw
  set B := lim.word.toNat with hBdef
  have hB : (B : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ B := by omega
  have hX : 2^(a+b+60)*x.n^(a+10) ≤ B := by
    have h1 : x.n^(a+10) ≤ ((pars.map (·+1)).prod)^(a+10) := Nat.pow_le_pow_left (by omega) _
    have h2 : 2^(a+b+60)*x.n^(a+10) ≤ polyBound (a+b+60) (a+10) pars :=
      Nat.mul_le_mul_left _ h1
    omega
  have hcl := h2q3wz_cells hz hg4 hlen
  have hn5 : 2^24*x.n^5 ≤ polyBound 24 5 pars := by
    unfold polyBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hsp : fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8+
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1) ≤ lim.space := by omega
  have hrfr' : r+5 ≤ fr := by simpa using hrfr
  have hrc9 : rc+9 ≤ frc := by simpa using hfC2
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = qw := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = rc := by simpa using hSeg 3 (by simp)
  have m4 : mem (r+4) = wid := by simpa using hSeg 4 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have g2 : mem (rc+2) = pl := by simpa using hSegC 2 (by simp)
  have g3 : mem (rc+3) = pr := by simpa using hSegC 3 (by simp)
  have lrr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have lg : ∀ i < 9, ((rc+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpanC i (by positivity) (by simp; omega); push_cast; simpa using this
  have c0 : mem ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have s0 : mem (rc+4) = (pcB x hp : ℤ) := by
    have e : (nGood : ℤ) = (pcB x hp : ℤ) := by rw [hNG]
    rw [← e]; simpa using hSegC 4 (by simp)
  obtain ⟨hl1,hl2,hl3⟩ := hTl
  obtain ⟨hr1,hr2,hr3⟩ := hTr
  have hpl : ∀ q < x.len, mem (pl+q) = ((h2q3wPos x hp source hn q).1 : ℤ) ∧ ((pl+q : ℕ) : ℤ) ∈ live :=
    fun q hq => ⟨hl3 q hq, by
      have := hl2 q (by positivity) (by exact_mod_cast hq); push_cast; simpa using this⟩
  have hpr : ∀ q < x.len, mem (pr+q) = ((h2q3wPos x hp source hn q).2 : ℤ) ∧ ((pr+q : ℕ) : ℤ) ∈ live :=
    fun q hq => ⟨hr3 q hq, by
      have := hr2 q (by positivity) (by exact_mod_cast hq); push_cast; simpa using this⟩
  have hspd := hOk.space
  have h100 : (100 : ℤ) ≤ lim.word := by
    have : 2^132 ≤ (2*x.n)^132 := Nat.pow_le_pow_left (by omega) 132
    have h' : ((2^132 : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast this
    have : (100 : ℤ) ≤ ((2^132 : ℕ) : ℤ) := by norm_num
    omega
  have hfr4 : fr+4 ≤ lim.space := by omega
  have rd : ∀ z, z < fr → zHdrMem mem fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) z = mem z :=
    fun z hz => zhdr_low hz
  have hld : ∀ r' : Set ℤ, live ⊆ r' → (∀ i < 4, ((fr+i : ℕ) : ℤ) ∈ r') →
      ZLd (zHdrMem mem fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp)) r' lim.space r fr r₁ qw rc wid ctx pl
        pr x.n x.s x.p (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) := by
    intro r' hsub hf4
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [rd _ (by omega)]; exact m1
    · rw [rd _ (by omega)]; exact m2
    · rw [rd _ (by omega)]; exact m3
    · rw [rd _ (by omega)]; exact m4
    · rw [rd _ (by omega)]; exact f1
    · rw [rd _ (by omega)]; exact g2
    · rw [rd _ (by omega)]; exact g3
    · rw [rd _ (by omega)]; exact c0
    · rw [rd _ (by omega)]; exact c5
    · rw [rd _ (by omega)]; exact c6
    · simp [zHdrMem]
    · simp [zHdrMem]
    · simp [zHdrMem]
    · simp [zHdrMem]
    · intro a' ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨by omega, hsub (lrr 1 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 2 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 3 (by omega))⟩
      · exact ⟨by omega, hsub (lrr 4 (by omega))⟩
      · exact ⟨by omega, hsub lr₁⟩
      · exact ⟨by omega, hsub (lg 2 (by omega))⟩
      · exact ⟨by omega, hsub (lg 3 (by omega))⟩
      · exact ⟨by omega, by simpa using hsub (lc 0 (by omega))⟩
      · exact ⟨by omega, hsub (lc 5 (by omega))⟩
      · exact ⟨by omega, hsub (lc 6 (by omega))⟩
      · exact ⟨by omega, by simpa using hf4 0 (by omega)⟩
      · exact ⟨by omega, hf4 1 (by omega)⟩
      · exact ⟨by omega, hf4 2 (by omega)⟩
      · exact ⟨by omega, hf4 3 (by omega)⟩
  have hpre := fun (r' : Set ℤ) (hsub : live ⊆ r') =>
    zx_mkpre (hp := hp) (hn := hn) (source := source) (fr := fr) a b hz hpl hpr (by omega) (by omega) r' hsub
  have hbv : ∀ q < x.len, ∀ v, (v = (h2q3wPos x hp source hn q).1 ∨ v = (h2q3wPos x hp source hn q).2) →
      4*v+4*h2q3wWidth x hp ≤ B ∧ v/h2q3wWidth x hp*zBands x.n x.p (h2q3wWidth x hp) ≤ B := by
    intro q hq v hv
    have hlt : v < x.n*2^Nat.clog 4 x.p := by
      rcases hv with rfl | rfl
      · exact (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).1
      · exact (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).2
    exact zsz_val hz hX hlt (zx_div_lt v hlt)
  obtain ⟨y1,y2,y3,y4⟩ := zsz_Y hz
  have hbig := zsz_big (fr := fr) hz hX (by omega)
  set W := h2q3wWidth x hp with hWdef
  set NN := zNN x.len (pcW x hp) with hNN
  have hNr : NN = x.len*runs x hp := by rw [hNN, zx_runs]; rfl
  have hW1 : 1 ≤ W := hz.W1
  have hTle : pcW x hp ≤ 11*mid x hp := by
    obtain ⟨-,hWM,-⟩ := pcLayout_size x hp hn hs hFit
    omega
  have hdv1 : zDivOk lim P (d+1) base := zDivOk_of hInst (by omega) h100
  have hdv2 : zDivOk lim P (d+2) base := zDivOk_of hInst (by omega) h100
  have hkb : 1 ≤ b := hb
  have hIE := h2q3wz_main_iends (lim := lim) (P := P) (d := d) (base := base) a b hSet hClog hCeil hPow hZero hMark
    hScan hFin hdv1 hdv2 hn hs hFit hWord (by omega) hsw (b := bb) (r := r) (fr := fr) (r₁ := r₁) (qw := qw)
    (rc := rc) (wid := wid) (ctx := ctx) (pl := pl) (pr := pr) (mem0 := mem) (live := live)
    m1 f1 m3 c0 c5 c6 s0 (lrr 1 (by omega)) (lrr 3 (by omega)) lr₁ (by simpa using lc 0 (by omega))
    (lc 5 (by omega)) (lc 6 (by omega)) (lg 4 (by omega)) (by omega) (by omega) (by omega) (by omega)
    (by omega) hB hsB hkb hbig hsp hW1 _ y1 y2 y3 y4 hld hpre
    (fun q hq => by
      rw [rd _ (by omega), (hpl q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inl rfl)).1)
    (fun q hq => by
      rw [rd _ (by omega), (hpr q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inr rfl)).1)
    (fun q hq => by
      rw [rd _ (by omega), (hpl q hq).1]
      simp only [Int.toNat_natCast]
      exact (hbv q hq _ (Or.inl rfl)).2)
  obtain ⟨σ',t,live',hExec,ht,o0,omem,osub,orec,oreq,ojob⟩ := hIE
  have hxin : ZXIn x hp source hn (zHdrMem mem fr W x.len (pcW x hp) (mid x hp))
      (live ∪ m3cells (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)) pl pr fr a b :=
    ⟨zmain_zero (hpre live subset_rfl),
      fun q hq => by rw [rd _ (by omega), (hpl q hq).1],
      fun q hq => by rw [rd _ (by omega), (hpr q hq).1]⟩
  have hreqv : ∀ i < NN, σ'.mem (fr+4+i) = ((h2q3wReqF a b x hp source hn i : ℕ) : ℤ) := fun i hi => by
    rw [omem]; exact zx_req a b hxin i hi
  have hjobv : ∀ i < NN, σ'.mem (fr+4+NN+i) = ((h2q3wJobF a b x hp i : ℕ) : ℤ) := fun i hi => by
    rw [omem]; exact (zx_job a b i).resolve_right (by omega)
  have hlowv : ∀ z < fr, σ'.mem z = mem z := fun z hz => by
    rw [omem, zfinal_low z (by omega), zhdr_low hz]
  have hrecv := fun i (hi : i < 8) => zfinal_rec (μ0 := zHdrMem mem fr W x.len (pcW x hp) (mid x hp)) (pl := pl) (pr := pr) (fr := fr)
      (r₁ := r₁) (qw := qw) (wid := wid) (n := x.n) (sv := x.s) (p := x.p) (W := W) (len := x.len)
      (T := pcW x hp) (mid := mid x hp) (ka := a) (kb := b) i hi
  have htg := zx_tags a b hxin
  have hcols : zCols (mid x hp) a b = h2q3wCols a b x hp := rfl
  have hcl2 : fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W+1) ≤ fr+polyBound 24 5 pars := by omega
  have hdense : ∀ (A L : ℕ), m3cells A L ⊆ live' → oracleLightDenseSpan live' A L := fun A L h i h0 h1 => by
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    apply h; simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega
  refine ⟨_,hE,σ',t,live',fr+4+NN+NN,fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W+1),?_,hExec,by simpa using o0,
    by omega,by omega,hcl2,?_,?_,hlowv,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) := rfl
    have hmain : t ≤ (2300000+2500*(a+b))*l2LayEnv 2 pars := by
      have := zsz_clock hz hg4 hlen hTle (lowChannelCount (mid x hp)) hc
      rw [hEq]; exact le_trans ht this
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : (2300000+2500*(a+b))*l2LayEnv 2 pars ≤ ((2300000+2500*(a+b))*Cenv+1)*(h2Env pars+1) :=
        calc _ ≤ (2300000+2500*(a+b))*(Cenv*(h2Env pars+1)) := Nat.mul_le_mul_left _ hb
          _ = ((2300000+2500*(a+b))*Cenv)*(h2Env pars+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · rw [omem]
    have := hrecv 0 (by norm_num); simpa using this
  · simpa using orec 0 (by norm_num)
  · refine h2q3wz_post a b hHead hQw hWid hlowv osub (reqT := fr+4) (jobT := fr+4+NN)
      (tags := (zScanMem (zMarkMem (m3zeroMem (zHdrMem mem fr W x.len (pcW x hp) (mid x hp))
        (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)) pl pr W (zBands x.n x.p W)
        (fr+4+NN+NN+8) x.len) (fr+4+NN+NN+8) (zBands x.n x.p W*zBands x.n x.p W+1)
        (fr+4+NN+NN+8+(zBands x.n x.p W*zBands x.n x.p W))).toNat*zChunks x.n x.s (pcW x hp) (mid x hp) a b)
      (cols := zCols (mid x hp) a b) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ htg hcols
    · intro i hi
      have hi8 : i < 8 := by simpa using hi
      rw [omem]; refine (hrecv i hi8).trans ?_
      exact List.getD_eq_getElem _ _ hi
    · intro i h0 h1
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have := orec j (by exact_mod_cast h1); push_cast at this ⊢; exact this
    · intro i hi; exact hreqv i (by omega)
    · intro i hi; exact hjobv i (by omega)
    · have e : (x.len:ℤ)*(runs x hp:ℤ) = (NN:ℤ) := by rw [hNr]; push_cast; ring
      rw [e]; exact hdense _ _ oreq
    · have e : (x.len:ℤ)*(runs x hp:ℤ) = (NN:ℤ) := by rw [hNr]; push_cast; ring
      rw [e]; exact hdense _ _ ojob

/-- `frontierH2Q3WT_tags`, proved. -/
theorem frontierH2Q3WT_tags_done : type_of% @frontierH2Q3WT_tags := h2q3wz_stage

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3WT_tags_done

end

/-! ### merged from `FrontierH2_Q3_DictWordsZWire` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: `frontierH2Q3W_tags_done`

The composition of `frontierH2Q3W_tags_of_parts` with the proved stages and math parts.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem frontierH2Q3W_tags_done : type_of% @frontierH2Q3W_tags := fun ps => by
  obtain ⟨Cp,hCp,hF⟩ := h2q3w_tags_facts_done
  refine ⟨Cp,hCp,fun Q hQp hU0 hU1 ⟨q,hq⟩ => ?_⟩
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hq ▸ hU0 : (0 : ℝ) ≤ (q : ℝ))
  have hU : Q.U = ((q.num.toNat : ℕ) : ℝ)/(q.den : ℕ) := by
    rw [hq]
    have hn : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    have : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast hn
    rw [this]
    exact_mod_cast (Rat.num_div_den q).symm
  obtain ⟨N₀,hN⟩ := hF q.num.toNat q.den q.den_pos (hU ▸ hU1)
  refine ⟨N₀,fun N hN₀ => ?_⟩
  obtain ⟨S₁⟩ := frontierH2Q3WT_ids_done ps
  obtain ⟨S₂⟩ := frontierH2Q3WT_tags_done q.num.toNat q.den q.den_pos ps
  refine ⟨S₁.seq (S₂.postMono fun lim x _ hp hn source plan b hb mem live r fr h => ?_)⟩
  obtain ⟨r₁,qw,wid,reqT,jobT,hH,hQw,⟨w1,w2,w3⟩,⟨q1,q2,q3⟩,⟨j1,j2,j3⟩⟩ := h
  have hgd : x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
    obtain ⟨-,-,-,-,-,ctx,-,-,-,-,-,⟨fr0,stop,hF,-⟩,-⟩ := hH
    have hg := hF.1.guard
    exact ⟨hg.1.1.1, hg.2.2⟩
  refine ⟨r₁,qw,wid,reqT,jobT,_,_,hH,hQw,w1,w2,w3,q2,q1,j2,j1,fun z => ?_,fun z z' h1 h2 => ?_,
    h2q3wt_volume_done q.num.toNat q.den q.den_pos (hU ▸ hU1) x hp source hn hgd.1 hgd.2,fun hR => ?_⟩
  · have hz := h2q3wt_req_lt_done q.num.toNat q.den x hp source hn z.val z.isLt
    rw [q3 z.val z.isLt,j3 z.val z.isLt]
    refine ⟨by positivity,by simp only []; exact_mod_cast hz.1,by positivity,by simp only []; exact_mod_cast hz.2⟩
  · rw [q3 z.val z.isLt,q3 z'.val z'.isLt] at h1
    rw [j3 z.val z.isLt,j3 z'.val z'.isLt] at h2
    simp only [] at h1 h2
    exact h2q3wt_obs_col_done q.num.toNat q.den x hp source hn plan b hb z z' (by exact_mod_cast h1)
      (by exact_mod_cast h2)
  · have hF' := hN x hp hn source (h2Regular_mono hN₀ hR)
    have e1 : (fun z : Fin (x.len*runs x hp) => (mem (reqT+z.val)).toNat) =
        fun z => h2q3wReqF q.num.toNat q.den x hp source hn z.val := by
      funext z; rw [q3 z.val z.isLt]; simp
    have e2 : (fun z : Fin (x.len*runs x hp) => (mem (jobT+z.val)).toNat) =
        fun z => h2q3wJobF q.num.toNat q.den x hp z.val := by
      funext z; rw [j3 z.val z.isLt]; simp
    rw [e1,e2,hU,hQp]
    exact hF'

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3W_tags_done

end

/-! ### merged from `FrontierH2_Q3_DictWordsVCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the program of `frontierH2Q3W_desc`

Frame `[b, r, fr]`, `r` the `H2Q3WTags` record `[fr₀,r₁,qw,wid,reqT,jobT,tags,cols]`.
```
v3 := M(r+1) ; v4 := M(v3+1) ; v13 := s ; v14 := p            -- r₁, ctx
v6 := clog₄(s·p) ; v7 := ceil(v6)                              -- M, T = M+k
v8 := T+T ; v15 := 2M ; v16 := C·2M+D-1 ; v17 := T+1
v18 := div(v16, D, v17) ; v19 := 2M - v18                      -- anchor, cap
v20 := fr+9 ; v21 := fr+10 ; v22 := v21+v8                     -- capTab, siteTab, record
M(v20) := v19 ; for v12 < v8: M(v21+v12) := 1
M(fr..fr+8) := [v8,1,v21,v20,v18,reqT,jobT,qw,wid]
M(v22..v22+4) := [v22+5, r₁, fr, tags, cols] ; v0 := v22
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Loads and the two calls, then `s`. -/
def h2q3wvAB (pClog pCeil : ℕ) (s : Stmt) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 13 (M (v 4 +' k 5)) ;;
  .set 14 (M (v 4 +' k 6)) ;; .call pClog [v 13,v 14] 6 ;; .call pCeil [v 6] 7 ;; s

/-- Sizes, anchor, cap and table addresses, then `s`. -/
def h2q3wvCC (pDiv : ℕ) (s : Stmt) : Stmt :=
  .set 8 (v 7 +' v 7) ;; .set 15 (v 6 +' v 6) ;;
  .set 16 ((k 8024864471460624 *' v 15) +' k 99999999999999999) ;; .set 17 (v 7 +' k 1) ;;
  .call pDiv [v 16,k 100000000000000000,v 17] 18 ;; .set 19 (v 15 -' v 18) ;;
  .set 20 (v 2 +' k 9) ;; .set 21 (v 2 +' k 10) ;; .set 22 (v 21 +' v 8) ;; s

def h2q3wvSites : Stmt := Stmt.for 12 (v 8) (.store (v 21 +' v 12) (k 1))

def h2q3wvRec : Stmt :=
  .set 24 (v 22 +' k 5) ;;
  .store (v 22) (v 24) ;; .store (v 22 +' k 1) (v 3) ;; .store (v 22 +' k 2) (v 2) ;;
  .store (v 22 +' k 3) (M (v 1 +' k 6)) ;; .store (v 22 +' k 4) (M (v 1 +' k 7)) ;;
  .set 0 (v 22)

def h2q3wvHdr : Stmt :=
  .store (v 20) (v 19) ;; h2q3wvSites ;;
  .store (v 2) (v 8) ;; .store (v 2 +' k 1) (k 1) ;; .store (v 2 +' k 2) (v 21) ;;
  .store (v 2 +' k 3) (v 20) ;; .store (v 2 +' k 4) (v 18) ;;
  .store (v 2 +' k 5) (M (v 1 +' k 4)) ;; .store (v 2 +' k 6) (M (v 1 +' k 5)) ;;
  .store (v 2 +' k 7) (M (v 1 +' k 2)) ;; .store (v 2 +' k 8) (M (v 1 +' k 3)) ;;
  h2q3wvRec

def h2q3wvBody (pClog pCeil pDiv : ℕ) : Stmt :=
  h2q3wvAB pClog pCeil (h2q3wvCC pDiv h2q3wvHdr)

/-- The library: body, `clog₄`, `ceil`, `div`. -/
def h2q3wvLib (base : ℕ) : Program :=
  [h2q3wvBody (base+1) (base+2) (base+3),pcClog4Body,pcCeilBody,h2q3sDivBody]

theorem h2q3wvLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wvLib base)) :
    P[base]? = some (h2q3wvBody (base+1) (base+2) (base+3)) ∧ P[base+1]? = some pcClog4Body ∧
      P[base+2]? = some pcCeilBody ∧ P[base+3]? = some h2q3sDivBody :=
  ⟨by simpa [h2q3wvLib] using h 0 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 1 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 2 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 3 (by simp [h2q3wvLib])⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVSites` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the site-table loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Sites

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop invariant after `j` stores. -/
def H2Q3WVInv (σ0 : State) (r0 : Set ℤ) (fr S j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 12 → σ.loc y = σ0.loc y) ∧ r0 ⊆ r ∧
  (∀ y, (y < fr+10 ∨ fr+10+j ≤ y) → σ.mem y = σ0.mem y) ∧
  ∀ i < j, σ.mem (fr+10+i) = 1 ∧ ((fr+10+i : ℕ) : ℤ) ∈ r

theorem h2q3wv_sites_iends {σ : State} {r : Set ℤ} {fr S : ℕ} (hS : Std lim)
    (h8 : σ.loc 8 = S) (h21 : σ.loc 21 = ((fr+10 : ℕ) : ℤ)) (hsp : fr+10+S ≤ lim.space) :
    IEnds lim P d h2q3wvSites σ r (S*20+10) fun σ' r' =>
      (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
      (∀ y, (y < fr+10 ∨ fr+10+S ≤ y) → σ'.mem y = σ.mem y) ∧
      ∀ i < S, σ'.mem (fr+10+i) = 1 ∧ ((fr+10+i : ℕ) : ℤ) ∈ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wvSites
  refine IEnds.for (H2Q3WVInv σ r fr S) S 8 ?_ ?_ ?_ ?_ (hw _ (by omega)) (by simp [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply,hy],fun _ h => h,fun y _ => rfl,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · intro j σ' r' hj h12 hI
    obtain ⟨i1,i2,i3,i4⟩ := hI
    have a8 : σ'.loc 8 = S := by rw [i1 8 (by norm_num),h8]
    have a21 : σ'.loc 21 = ((fr+10 : ℕ) : ℤ) := by rw [i1 21 (by norm_num),h21]
    refine IEnds.storeLP (b := fr+10+j) (z := 1) (IPR.addN (IPR.var a21) (IPR.var h12)
      (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.const (hw 1 (by omega))) (by omega)
      (by simp [Expr.cost]) ?_
    intro σ'' hl hm hk
    refine ⟨by rw [hl]; exact h12,fun y hy => ?_,i2.trans (Set.subset_insert _ _),
      fun y hy => ?_,fun i hi => ?_⟩
    · simp only [Function.update_apply,hy,ite_false]; rw [hl]; exact i1 y hy
    · have hne : y ≠ fr+10+j := by omega
      rw [hk y hne]; exact i3 y (by omega)
    · by_cases hij : i = j
      · subst hij; exact ⟨by rw [hm],by simp⟩
      · have hne : fr+10+i ≠ fr+10+j := by omega
        refine ⟨by rw [hk _ hne]; exact (i4 i (by omega)).1,Set.mem_insert_of_mem _ (i4 i (by omega)).2⟩
  · intro σ' r' h12 hI
    exact ⟨hI.1,hI.2.1,hI.2.2.1,hI.2.2.2⟩
  · intro j σ' r' hj h12 hI
    have a8 : σ'.loc 8 = S := by rw [hI.1 8 (by norm_num),h8]
    exact ⟨trivial,by simp [Expr.val,a8],trivial⟩

end Sites

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the loads and the calls (`M`, `T`, anchor, cap)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Pre

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The loads and the calls of `clog₄` and `ceil`. -/
theorem h2q3wv_ab_iends {pClog pCeil : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) (hd : d < lim.depth) (hS : Std lim)
    {s p Mi Tw Bb : ℕ} (hMi : Nat.clog 4 (s*p) = Mi) (hT : ∀ j, j < Tw ↔ 1000*j < 10107*Mi)
    (hMT : Mi ≤ Tw) (hB : (Bb : ℤ) ≤ lim.word) (hB1 : 4^Mi ≤ Bb) (hB2 : 10107 ≤ Bb)
    (hBT : 1000*Tw+1000 ≤ Bb) (hBN : 10107*Mi ≤ Bb)
    {σ : State} {r : Set ℤ} {R fr r₁ ctx : ℕ} (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (R+1) = r₁) (f1 : σ.mem (r₁+1) = ctx) (c5 : σ.mem (ctx+5) = s)
    (c6 : σ.mem (ctx+6) = p) (l1 : ((R+1 : ℕ) : ℤ) ∈ r) (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ r)
    (k5 : ((ctx+5 : ℕ) : ℤ) ∈ r) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ r)
    (hR : R+1 < lim.space) (hr₁ : r₁+1 < lim.space) (hctx : ctx+6 < lim.space)
    {cont : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop} (hT0 : 22*Tw+200 ≤ T)
    (hk : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = R → σ'.loc 2 = fr → σ'.loc 3 = r₁ → σ'.loc 6 = Mi →
      σ'.loc 7 = Tw → σ'.mem = σ.mem → r ⊆ r' → IEnds lim P d cont σ' r' (T-(22*Tw+200)) Q) :
    IEnds lim P d (h2q3wvAB pClog pCeil cont) σ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hBw : ∀ y : ℕ, y ≤ Bb → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hB
  unfold h2q3wvAB
  refine IEnds.setI (z := (r₁ : ℤ)) (IPR.load (IPR.addN (IPR.var h1) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega))) (by omega) m1 l1) (by dcost) fun σ1 a3 g1 e1 => ?_
  refine IEnds.setI (z := (ctx : ℤ)) (IPR.load (IPR.addN (IPR.var a3)
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (by omega) (by rw [e1,f1]) lr₁) (by dcost)
    fun σ2 a4 g2 e2 => ?_
  have q4 : σ2.loc 4 = ctx := a4
  refine IEnds.setI (z := (s : ℤ)) (IPR.load (IPR.addN (IPR.var a4) (IPR.const (hw 5 (by omega)))
    (hw _ (by omega))) (by omega) (by rw [e2,e1,c5]) k5) (by dcost) fun σ3 a13 g3 e3 => ?_
  refine IEnds.setI (z := (p : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [g3 4 (by omega),a4]))
    (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega) (by rw [e3,e2,e1,c6]) k6) (by dcost)
    fun σ4 a14 g4 e4 => ?_
  have o13 : σ4.loc 13 = s := by rw [g4 13 (by omega),a13]
  have o3 : σ4.loc 3 = r₁ := by rw [g4 3 (by omega),g3 3 (by omega),g2 3 (by omega),a3]
  have o1 : σ4.loc 1 = R := by rw [g4 1 (by omega),g3 1 (by omega),g2 1 (by omega),g1 1 (by omega),h1]
  have o2 : σ4.loc 2 = fr := by rw [g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2]
  have em : σ4.mem = σ.mem := by rw [e4,e3,e2,e1]
  refine IEnds.callI (vals := [(s : ℤ),(p : ℤ)])
    (l2wp_clog_imeets (d := d+1) (s := s) (q := p) (B := Bb) (μ := σ4.mem) (r := r) hClog hB
      (by rw [hMi]; exact hB1) (by omega)) (List.Forall₂.cons (IPR.var o13)
      (List.Forall₂.cons (IPR.var a14) List.Forall₂.nil)) hd (by dcost) ?_
  intro ret μ' r' ⟨hret,hμ,hr⟩ σ5 a6 g5 m5
  rw [hMi] at hret
  refine IEnds.callI (vals := [(Mi : ℤ)])
    (l2wp_ceil_imeets (d := d+1) (M := Mi) (T := Tw) (B := Bb) (μ := σ5.mem) (r := r') hCeil hB hT hBT
      hBN hB2) (List.Forall₂.cons (IPR.var (by rw [a6,hret])) List.Forall₂.nil) hd (by dcost) ?_
  intro ret2 μ2 r2 ⟨hret2,hμ2,hr2⟩ σ6 a7 g6 m6
  refine (hk σ6 r2 ?_ ?_ ?_ ?_ (a7.trans hret2) ?_ (hr.trans hr2)).mono (by dcost) (fun _ _ h => h)
  · rw [g6 1 (by omega),g5 1 (by omega),o1]
  · rw [g6 2 (by omega),g5 2 (by omega),o2]
  · rw [g6 3 (by omega),g5 3 (by omega),o3]
  · rw [g6 6 (by omega),a6,hret]
  · rw [m6,hμ2,m5,hμ,em]

/-- The anchor `⌈C·2M/D⌉`. -/
def h2q3wvAnch (Mi : ℕ) : ℕ := (8024864471460624*(Mi+Mi)+99999999999999999)/100000000000000000

set_option maxHeartbeats 8000000 in
/-- The anchor (one call of `div`), the cap, and the table addresses. -/
theorem h2q3wv_cc_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {Mi Tw R fr r₁ : ℕ} (hMT : Mi ≤ Tw)
    (hW : ((4*(100000000000000000*2^Tw) : ℕ) : ℤ) ≤ lim.word)
    (hsp : fr+10+(Tw+Tw)+5 ≤ lim.space) {σ : State} {r : Set ℤ} (h1 : σ.loc 1 = R)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁) (h6 : σ.loc 6 = Mi) (h7 : σ.loc 7 = Tw)
    {cont : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop} (hT0 : 40*Tw+200 ≤ T)
    (hk : ∀ (σ' : State) (r' : Set ℤ), σ'.loc 1 = R → σ'.loc 2 = fr → σ'.loc 3 = r₁ → σ'.loc 8 = ((Tw+Tw : ℕ) : ℤ) →
      σ'.loc 18 = ((h2q3wvAnch Mi : ℕ) : ℤ) → σ'.loc 19 = ((Mi+Mi-h2q3wvAnch Mi : ℕ) : ℤ) →
      σ'.loc 20 = ((fr+9 : ℕ) : ℤ) → σ'.loc 21 = ((fr+10 : ℕ) : ℤ) →
      σ'.loc 22 = ((fr+10+(Tw+Tw) : ℕ) : ℤ) → σ'.mem = σ.mem → r ⊆ r' →
      IEnds lim P d cont σ' r' (T-(40*Tw+200)) Q) :
    IEnds lim P d (h2q3wvCC pDiv cont) σ r T Q := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hP : Tw < 2^Tw := Nat.lt_two_pow_self
  have hP2 : 2^(Tw+1) = 2*2^Tw := by rw [pow_succ]; ring
  set P2 := 2^Tw with hP2d
  have hWd : ∀ y : ℕ, y ≤ 4*(100000000000000000*P2) → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hNlt : 8024864471460624*(Mi+Mi)+99999999999999999 < 100000000000000000*2^(Tw+1) := by
    rw [hP2]; omega
  unfold h2q3wvCC
  refine IEnds.setI (z := ((Tw+Tw : ℕ) : ℤ)) (IPR.addN (IPR.var h7) (IPR.var h7)
    (hw _ (by omega))) (by dcost) fun σ1 a8 g1 e1 => ?_
  refine IEnds.setI (z := ((Mi+Mi : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g1 6 (by omega),h6]))
    (IPR.var (by rw [g1 6 (by omega),h6])) (hw _ (by omega))) (by dcost) fun σ2 a15 g2 e2 => ?_
  refine IEnds.setI (z := ((8024864471460624*(Mi+Mi)+99999999999999999 : ℕ) : ℤ))
    (IPR.addN (IPR.mulN (IPR.const (hWd _ (by omega))) (IPR.var a15) (hWd _ (by omega)))
      (IPR.const (hWd _ (by omega))) (hWd _ (by omega))) (by dcost) fun σ3 a16 g3 e3 => ?_
  refine IEnds.setI (z := ((Tw+1 : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g3 7 (by omega),g2 7 (by omega),
    g1 7 (by omega),h7])) (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (by dcost)
    fun σ4 a17 g4 e4 => ?_
  have hm4 : σ4.mem = σ.mem := by rw [e4,e3,e2,e1]
  refine IEnds.callI (vals := [((8024864471460624*(Mi+Mi)+99999999999999999 : ℕ) : ℤ),
    ((100000000000000000 : ℕ) : ℤ),((Tw+1 : ℕ) : ℤ)])
    (h2q3bDiv_imeets (d := d) (μ := σ4.mem) (r := r) hS (by norm_num) hPd (by exact hNlt)
      (by rw [hP2]; exact hWd _ (by omega)) (hWd _ (by have := hP; omega)))
    (List.Forall₂.cons (IPR.var (by rw [g4 16 (by omega),a16])) (List.Forall₂.cons
      (IPR.const (hWd _ (by omega))) (List.Forall₂.cons (IPR.var a17) List.Forall₂.nil))) hd
    (by dcost) ?_
  intro ret μ' r' ⟨hret,hμ,hr⟩ σ5 a18 g5 m5
  have hA : ret = ((h2q3wvAnch Mi : ℕ) : ℤ) := by rw [hret]; rfl
  have b15 : σ5.loc 15 = ((Mi+Mi : ℕ) : ℤ) := by rw [g5 15 (by omega),g4 15 (by omega),g3 15 (by omega),a15]
  have hAle : h2q3wvAnch Mi ≤ Mi+Mi := by unfold h2q3wvAnch; omega
  refine IEnds.setI (z := ((Mi+Mi-h2q3wvAnch Mi : ℕ) : ℤ)) (IPR.subN (IPR.var b15)
    (IPR.var (by rw [a18,hA])) hAle (hw _ (by omega))) (by dcost) fun σ6 a19 g6 e6 => ?_
  refine IEnds.setI (z := ((fr+9 : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [g6 2 (by omega),g5 2 (by omega),
    g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2])) (IPR.const (hw 9 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ7 a20 g7 e7 => ?_
  have b2 : σ7.loc 2 = fr := by rw [g7 2 (by omega),g6 2 (by omega),g5 2 (by omega),
    g4 2 (by omega),g3 2 (by omega),g2 2 (by omega),g1 2 (by omega),h2]
  refine IEnds.setI (z := ((fr+10 : ℕ) : ℤ)) (IPR.addN (IPR.var b2) (IPR.const (hw 10 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ8 a21 g8 e8 => ?_
  have b8 : σ8.loc 8 = ((Tw+Tw : ℕ) : ℤ) := by rw [g8 8 (by omega),g7 8 (by omega),g6 8 (by omega),
    g5 8 (by omega),g4 8 (by omega),g3 8 (by omega),g2 8 (by omega),a8]
  refine IEnds.setI (z := ((fr+10+(Tw+Tw) : ℕ) : ℤ)) (IPR.addN (IPR.var a21) (IPR.var b8)
    (hw _ (by omega))) (by dcost) fun σ9 a22 g9 e9 => ?_
  have hall := (hk σ9 r' (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h1])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h2])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,h3])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,g4,g3,g2,g1,a8])
    (by simp (disch := omega) only [g9,g8,g7,g6,g5,a18,hA])
    (by simp (disch := omega) only [g9,g8,g7,a19])
    (by simp (disch := omega) only [g9,g8,a20])
    (by simp (disch := omega) only [g9,a21]) a22
    (by simp only [e9,e8,e7,e6,m5,hμ,e4,e3,e2,e1]) (by rw [hr]))
  exact hall.mono (by dcost) (fun _ _ h => h)

end Pre

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVRec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the final record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Rec

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- The record `[fr+S+15, r₁, fr, tags, cols]` at `fr+10+S`. -/
theorem h2q3wv_rec_iends (hS : Std lim) {σ : State} {r live : Set ℤ}
    {R fr r₁ qw wid reqT jobT tags cols S A cap : ℕ} {mem0 : ℕ → ℤ}
    (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁)
    (h22 : σ.loc 22 = ((fr+10+S : ℕ) : ℤ)) (m6 : mem0 (R+6) = tags) (m7 : mem0 (R+7) = cols)
    (l6 : ((R+6 : ℕ) : ℤ) ∈ live) (l7 : ((R+7 : ℕ) : ℤ) ∈ live) (hsub : live ⊆ r)
    (hkeep : ∀ z < fr, σ.mem z = mem0 z) (hR8 : R+8 ≤ fr)
    (hHdr : H2Q3WVHdr σ.mem r fr S A cap qw wid reqT jobT) (hsp : fr+10+S+5 ≤ lim.space)
    {T : ℕ} (hT : 100 ≤ T) :
    IEnds lim P d h2q3wvRec σ r T fun σ' r' =>
      σ'.loc 0 = ((fr+10+S : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr S A cap r₁ qw wid reqT jobT tags cols := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hd1,hd2,hd3,hd4⟩ := hHdr
  unfold h2q3wvRec
  refine IEnds.setI (z := ((fr+10+S+5 : ℕ) : ℤ)) (IPR.addN (IPR.var h22) (IPR.const (hw 5 (by omega)))
    (hw _ (by omega))) (by dcost) fun σ1 a24 g1 e1 => ?_
  have b22 : σ1.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [g1 22 (by omega),h22]
  refine IEnds.storeI (b := fr+10+S) (z := ((fr+10+S+5 : ℕ) : ℤ)) (IPR.var b22) (IPR.var a24)
    (by omega) (by dcost) fun σ2 l2 m2' k2 => ?_
  have c22 : σ2.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l2,b22]
  have c3 : σ2.loc 3 = r₁ := by rw [l2,g1 3 (by omega),h3]
  have c2 : σ2.loc 2 = fr := by rw [l2,g1 2 (by omega),h2]
  have c1 : σ2.loc 1 = R := by rw [l2,g1 1 (by omega),h1]
  refine IEnds.storeI (b := fr+10+S+1) (z := (r₁ : ℤ)) (IPR.addN (IPR.var c22) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.var c3) (by omega) (by dcost)
    fun σ3 l3 m3' k3 => ?_
  have d22 : σ3.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l3,c22]
  have d2 : σ3.loc 2 = fr := by rw [l3,c2]
  have d1 : σ3.loc 1 = R := by rw [l3,c1]
  refine IEnds.storeI (b := fr+10+S+2) (z := (fr : ℤ)) (IPR.addN (IPR.var d22) (IPR.const (hw 2 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.var d2) (by omega) (by dcost)
    fun σ4 l4 m4' k4 => ?_
  have e22 : σ4.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l4,d22]
  have e1' : σ4.loc 1 = R := by rw [l4,d1]
  have mm4 : ∀ y < fr+10+S, σ4.mem y = σ.mem y := fun y hy => by
    rw [k4 y (by omega),k3 y (by omega),k2 y (by omega)]
    have : σ1.mem = σ.mem := e1
    rw [this]
  refine IEnds.storeI (b := fr+10+S+3) (z := (tags : ℤ)) (IPR.addN (IPR.var e22) (IPR.const (hw 3 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.load (IPR.addN (IPR.var e1')
      (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega)
      (by rw [mm4 _ (by omega),hkeep _ (by omega),m6]) (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (hsub l6))))) (by omega) (by dcost)
    fun σ5 l5 m5' k5 => ?_
  have f22 : σ5.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l5,e22]
  have f1' : σ5.loc 1 = R := by rw [l5,e1']
  have mm5 : ∀ y < fr+10+S, σ5.mem y = σ.mem y := fun y hy => by
    rw [k5 y (by omega),mm4 y hy]
  refine IEnds.storeI (b := fr+10+S+4) (z := (cols : ℤ)) (IPR.addN (IPR.var f22) (IPR.const (hw 4 (by omega)))
    (hw _ (by omega)) |>.eq (by push_cast; ring)) (IPR.load (IPR.addN (IPR.var f1')
      (IPR.const (hw 7 (by omega))) (hw _ (by omega))) (by omega)
      (by rw [mm5 _ (by omega),hkeep _ (by omega),m7]) (by simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (hsub l7)))))) (by omega) (by dcost)
    fun σ6 l6' m6' k6 => ?_
  have g22 : σ6.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [l6',f22]
  refine IEnds.setLP (z := ((fr+10+S : ℕ) : ℤ)) (IPR.var g22) (by dcost) fun σ7 a0 g7 e7 => ?_
  have mm6 : ∀ y < fr+10+S, σ6.mem y = σ.mem y := fun y hy => by
    rw [k6 y (by omega),mm5 y hy]
  have mm7 : ∀ y < fr+10+S, σ7.mem y = σ.mem y := fun y hy => by rw [e7,mm6 y hy]
  refine ⟨a0,fun z hz => ?_,?_,?_⟩
  · rw [mm7 z (by omega),hkeep z hz]
  · exact hsub.trans (by
      intro z hz; simp only [Set.mem_insert_iff]; right; right; right; right; right; exact hz)
  · refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro i hi; have : i < 9 := by simpa using hi
      rw [mm7 _ (by omega)]; exact hd1 i hi
    · rw [mm7 _ (by omega)]; exact hd2
    · intro i hi; rw [mm7 _ (by omega)]; exact hd3 i hi
    · intro i h0 h1
      have := hd4 i h0 h1
      simp only [Set.mem_insert_iff]; right; right; right; right; right; exact this
    · intro i hi
      have : i < 5 := by simpa using hi
      rw [e7]
      interval_cases i
      · simp (disch := omega) [k6,k5,k4,k3,m2']
      · simp (disch := omega) [k6,k5,k4,m3']
      · simp (disch := omega) [k6,k5,m4']
      · simp (disch := omega) [k6,m5']
      · simp [m6']
    · apply h2q3wv_span_of; intro i hi
      by_cases h : i < S+10
      · have := h2q3wv_span hd4 h
        simp only [Set.mem_insert_iff]; right; right; right; right; right; exact this
      · simp only [Set.mem_insert_iff]; push_cast; omega
end Rec

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVHdr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the cap, the site table and the header
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Hdr

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3wv_hdr_iends (hS : Std lim) {σ : State} {r live : Set ℤ}
    {R fr r₁ qw wid reqT jobT tags cols S A cap : ℕ} {mem0 : ℕ → ℤ}
    (h1 : σ.loc 1 = R) (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = r₁) (h8 : σ.loc 8 = S)
    (h18 : σ.loc 18 = A) (h19 : σ.loc 19 = cap) (h20 : σ.loc 20 = ((fr+9 : ℕ) : ℤ))
    (h21 : σ.loc 21 = ((fr+10 : ℕ) : ℤ)) (h22 : σ.loc 22 = ((fr+10+S : ℕ) : ℤ))
    (m2 : mem0 (R+2) = qw) (m3 : mem0 (R+3) = wid) (m4 : mem0 (R+4) = reqT)
    (m5 : mem0 (R+5) = jobT) (m6 : mem0 (R+6) = tags) (m7 : mem0 (R+7) = cols)
    (lv : ∀ i, 2 ≤ i → i ≤ 7 → ((R+i : ℕ) : ℤ) ∈ live) (hsub : live ⊆ r)
    (hkeep : ∀ z < fr, σ.mem z = mem0 z) (hR8 : R+8 ≤ fr) (hsp : fr+10+S+5 ≤ lim.space)
    {T : ℕ} (hT : S*20+500 ≤ T) :
    IEnds lim P d h2q3wvHdr σ r T fun σ' r' =>
      σ'.loc 0 = ((fr+10+S : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr S A cap r₁ qw wid reqT jobT tags cols := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wvHdr
  refine IEnds.storeI (b := fr+9) (z := (cap : ℤ)) (IPR.var h20) (IPR.var h19) (by omega) (by dcost)
    fun σ1 l1 m1' k1 => ?_
  refine IEnds.thenI (S*20+10) (h2q3wv_sites_iends (σ := σ1) (r := insert ((fr+9 : ℕ) : ℤ) r) (fr := fr)
    (S := S) hS (by rw [l1,h8]) (by rw [l1,h21]) (by omega)) (by dcost) ?_
  rintro σ2 r2 ⟨s1,s2,s3,s4⟩
  have n1 : σ2.loc 1 = R := by rw [s1 1 (by omega),l1,h1]
  have n2 : σ2.loc 2 = fr := by rw [s1 2 (by omega),l1,h2]
  have n3 : σ2.loc 3 = r₁ := by rw [s1 3 (by omega),l1,h3]
  have n8 : σ2.loc 8 = S := by rw [s1 8 (by omega),l1,h8]
  have n18 : σ2.loc 18 = A := by rw [s1 18 (by omega),l1,h18]
  have n20 : σ2.loc 20 = ((fr+9 : ℕ) : ℤ) := by rw [s1 20 (by omega),l1,h20]
  have n21 : σ2.loc 21 = ((fr+10 : ℕ) : ℤ) := by rw [s1 21 (by omega),l1,h21]
  have n22 : σ2.loc 22 = ((fr+10+S : ℕ) : ℤ) := by rw [s1 22 (by omega),l1,h22]
  have hr2 : ∀ z, z ∈ r → z ∈ r2 := fun z hz => s2 (Set.mem_insert_of_mem _ hz)
  have n9 : ((fr+9 : ℕ) : ℤ) ∈ r2 := s2 (Set.mem_insert _ _)
  have mk2 : ∀ y, y < fr+9 → σ2.mem y = σ.mem y := fun y hy => by
    rw [s3 y (Or.inl (by omega)),k1 y (by omega)]
  have mk2' : σ2.mem (fr+9) = cap := by rw [s3 (fr+9) (Or.inl (by omega)),m1']
  have b2 : ∀ y < fr, σ2.mem y = mem0 y := fun y hy => by
    rw [s3 y (Or.inl (by omega)),k1 y (by omega),hkeep y hy]
  have hL2 : σ2.loc = σ2.loc := rfl
  refine IEnds.storeI (b := fr) (z := (S : ℤ)) (IPR.var (by rw [hL2]; exact n2))
    (IPR.var (by rw [hL2]; exact n8)) (by omega) (by dcost)
    fun σ3 l3 w3 k3 => ?_
  have hL3 : σ3.loc = σ2.loc := by rw [l3,hL2]
  have b3 : ∀ y < fr, σ3.mem y = mem0 y := fun y hy => by rw [k3 y (by omega),b2 y hy]
  refine IEnds.storeI (b := fr+1) (z := 1) ((IPR.addN (IPR.var (by rw [hL3]; exact n2)) (IPR.const (hw 1 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    ((IPR.const (n := 1) (hw 1 (by omega))).eq (by norm_num)) (by omega) (by dcost)
    fun σ4 l4 w4 k4 => ?_
  have hL4 : σ4.loc = σ2.loc := by rw [l4,hL3]
  have b4 : ∀ y < fr, σ4.mem y = mem0 y := fun y hy => by rw [k4 y (by omega),b3 y hy]
  refine IEnds.storeI (b := fr+2) (z := ((fr+10 : ℕ) : ℤ)) ((IPR.addN (IPR.var (by rw [hL4]; exact n2)) (IPR.const (hw 2 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL4]; exact n21)) (by omega) (by dcost)
    fun σ5 l5 w5 k5 => ?_
  have hL5 : σ5.loc = σ2.loc := by rw [l5,hL4]
  have b5 : ∀ y < fr, σ5.mem y = mem0 y := fun y hy => by rw [k5 y (by omega),b4 y hy]
  refine IEnds.storeI (b := fr+3) (z := ((fr+9 : ℕ) : ℤ)) ((IPR.addN (IPR.var (by rw [hL5]; exact n2)) (IPR.const (hw 3 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL5]; exact n20)) (by omega) (by dcost)
    fun σ6 l6 w6 k6 => ?_
  have hL6 : σ6.loc = σ2.loc := by rw [l6,hL5]
  have b6 : ∀ y < fr, σ6.mem y = mem0 y := fun y hy => by rw [k6 y (by omega),b5 y hy]
  refine IEnds.storeI (b := fr+4) (z := (A : ℤ)) ((IPR.addN (IPR.var (by rw [hL6]; exact n2)) (IPR.const (hw 4 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.var (by rw [hL6]; exact n18)) (by omega) (by dcost)
    fun σ7 l7 w7 k7 => ?_
  have hL7 : σ7.loc = σ2.loc := by rw [l7,hL6]
  have b7 : ∀ y < fr, σ7.mem y = mem0 y := fun y hy => by rw [k7 y (by omega),b6 y hy]
  refine IEnds.storeI (b := fr+5) (z := (reqT : ℤ)) ((IPR.addN (IPR.var (by rw [hL7]; exact n2)) (IPR.const (hw 5 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL7]; exact n1)) (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (by omega) (by rw [b7 _ (by omega),m4]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 4 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ8 l8 w8 k8 => ?_
  have hL8 : σ8.loc = σ2.loc := by rw [l8,hL7]
  have b8 : ∀ y < fr, σ8.mem y = mem0 y := fun y hy => by rw [k8 y (by omega),b7 y hy]
  refine IEnds.storeI (b := fr+6) (z := (jobT : ℤ)) ((IPR.addN (IPR.var (by rw [hL8]; exact n2)) (IPR.const (hw 6 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL8]; exact n1)) (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (by omega) (by rw [b8 _ (by omega),m5]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 5 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ9 l9 w9 k9 => ?_
  have hL9 : σ9.loc = σ2.loc := by rw [l9,hL8]
  have b9 : ∀ y < fr, σ9.mem y = mem0 y := fun y hy => by rw [k9 y (by omega),b8 y hy]
  refine IEnds.storeI (b := fr+7) (z := (qw : ℤ)) ((IPR.addN (IPR.var (by rw [hL9]; exact n2)) (IPR.const (hw 7 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL9]; exact n1)) (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (by omega) (by rw [b9 _ (by omega),m2]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 2 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ10 l10 w10 k10 => ?_
  have hL10 : σ10.loc = σ2.loc := by rw [l10,hL9]
  have b10 : ∀ y < fr, σ10.mem y = mem0 y := fun y hy => by rw [k10 y (by omega),b9 y hy]
  refine IEnds.storeI (b := fr+8) (z := (wid : ℤ)) ((IPR.addN (IPR.var (by rw [hL10]; exact n2)) (IPR.const (hw 8 (by omega))) (hw _ (by omega))).eq (by push_cast; ring))
    (IPR.load (IPR.addN (IPR.var (by rw [hL10]; exact n1)) (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (by omega) (by rw [b10 _ (by omega),m3]) (by simp only [Set.mem_insert_iff]; have := hr2 _ (hsub (lv 3 (by omega) (by omega))); tauto)) (by omega) (by dcost)
    fun σ11 l11 w11 k11 => ?_
  have hL11 : σ11.loc = σ2.loc := by rw [l11,hL10]
  have b11 : ∀ y < fr, σ11.mem y = mem0 y := fun y hy => by rw [k11 y (by omega),b10 y hy]
  have hhi : ∀ y, fr+9 ≤ y → σ11.mem y = σ2.mem y := fun y hy => by
    rw [k11 y (by omega),k10 y (by omega),k9 y (by omega),k8 y (by omega),k7 y (by omega),k6 y (by omega),k5 y (by omega),k4 y (by omega),k3 y (by omega)]
  refine IEnds.mono (h2q3wv_rec_iends hS (σ := σ11) (r := _) (live := live) (R := R) (fr := fr) (r₁ := r₁)
    (qw := qw) (wid := wid) (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols) (S := S) (A := A)
    (cap := cap) (mem0 := mem0) (by rw [hL11]; exact n1) (by rw [hL11]; exact n2)
    (by rw [hL11]; exact n3) (by rw [hL11]; exact n22) m6 m7 (lv 6 (by omega) (by omega))
    (lv 7 (by omega) (by omega)) ?_ b11 hR8 ?_ hsp (T := 100) le_rfl) (by dcost) (fun _ _ h => h)
  · intro z hz
    have := hr2 _ (hsub hz)
    simp only [Set.mem_insert_iff]; tauto
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have hi9 : i < 9 := by simpa using hi
      interval_cases i
      · show σ11.mem (fr+0) = (S : ℤ)
        rw [Nat.add_zero]; rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega),k5 _ (by omega),k4 _ (by omega)]; exact w3
      · show σ11.mem (fr+1) = 1
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega),k5 _ (by omega)]; exact w4
      · show σ11.mem (fr+2) = ((fr+10 : ℕ) : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega),k6 _ (by omega)]; exact w5
      · show σ11.mem (fr+3) = ((fr+9 : ℕ) : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega),k7 _ (by omega)]; exact w6
      · show σ11.mem (fr+4) = (A : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega),k8 _ (by omega)]; exact w7
      · show σ11.mem (fr+5) = (reqT : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega),k9 _ (by omega)]; exact w8
      · show σ11.mem (fr+6) = (jobT : ℤ)
        rw [k11 _ (by omega),k10 _ (by omega)]; exact w9
      · show σ11.mem (fr+7) = (qw : ℤ)
        rw [k11 _ (by omega)]; exact w10
      · show σ11.mem (fr+8) = (wid : ℤ)
        exact w11

    · rw [hhi _ (by omega)]; exact mk2'
    · intro i hi; rw [hhi _ (by omega)]; exact (s4 i hi).1
    · intro i h0 h1
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have hj : j < S+10 := by exact_mod_cast h1
      by_cases h9 : j < 9
      · simp only [Set.mem_insert_iff]; push_cast; omega
      · by_cases h10 : j < 10
        · have := n9
          have e : j = 9 := by omega
          subst e
          simp only [Set.mem_insert_iff]; push_cast at this ⊢; tauto
        · have := (s4 (j-10) (by omega)).2
          rw [show fr+10+(j-10) = fr+j by omega] at this
          simp only [Set.mem_insert_iff]; right; right; right; right; right; right; right; right; right
          exact_mod_cast this

end Hdr

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the body. -/
def h2q3wvTime (Tw : ℕ) : ℕ := 120*Tw+1200

set_option maxHeartbeats 8000000 in
theorem h2q3wv_run {pClog pCeil pDiv : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hS : Std lim) {s p Mi Tw Bb : ℕ} (hMi : Nat.clog 4 (s*p) = Mi)
    (hT : ∀ j, j < Tw ↔ 1000*j < 10107*Mi) (hMT : Mi ≤ Tw) (hB : (Bb : ℤ) ≤ lim.word)
    (hB1 : 4^Mi ≤ Bb) (hB2 : 10107 ≤ Bb) (hBT : 1000*Tw+1000 ≤ Bb) (hBN : 10107*Mi ≤ Bb)
    (hW : ((4*(100000000000000000*2^Tw) : ℕ) : ℤ) ≤ lim.word)
    {b R fr r₁ ctx qw wid reqT jobT tags cols : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (m1 : mem0 (R+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (c5 : mem0 (ctx+5) = s)
    (c6 : mem0 (ctx+6) = p) (m2 : mem0 (R+2) = qw) (m3 : mem0 (R+3) = wid)
    (m4 : mem0 (R+4) = reqT) (m5 : mem0 (R+5) = jobT) (m6 : mem0 (R+6) = tags)
    (m7 : mem0 (R+7) = cols) (lv : ∀ i, 1 ≤ i → i ≤ 7 → ((R+i : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (hR8 : R+8 ≤ fr) (hr₁ : r₁+1 < lim.space)
    (hctx : ctx+6 < lim.space) (hsp : fr+10+(Tw+Tw)+5 ≤ lim.space) :
    IEnds lim P d (h2q3wvBody pClog pCeil pDiv) ⟨frame [(b : ℤ),(R : ℤ),(fr : ℤ)],mem0⟩ live
      (h2q3wvTime Tw) fun σ' r' =>
      σ'.loc 0 = ((fr+10+(Tw+Tw) : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧ live ⊆ r' ∧
      H2Q3WVOut σ'.mem r' fr (Tw+Tw) (h2q3wvAnch Mi) (Mi+Mi-h2q3wvAnch Mi) r₁ qw wid reqT jobT
        tags cols := by
  unfold h2q3wvBody
  refine h2q3wv_ab_iends hClog hCeil hd hS hMi hT hMT hB hB1 hB2 hBT hBN
    (σ := ⟨frame [(b : ℤ),(R : ℤ),(fr : ℤ)],mem0⟩) (r := live) (R := R) (fr := fr) (r₁ := r₁) (ctx := ctx)
    (by simp [frame]) (by simp [frame]) m1 f1 c5 c6
    (by simpa using lv 1 le_rfl (by norm_num)) lr₁ k5 k6 (by omega) hr₁ hctx
    (by unfold h2q3wvTime; omega) ?_
  intro σ1 r1 a1 a2 a3 a6 a7 am hr1
  refine h2q3wv_cc_iends hPd hd hS hMT hW hsp a1 a2 a3 a6 a7 (by unfold h2q3wvTime; omega) ?_
  intro σ2 r2 b1 b2 b3 b8 b18 b19 b20 b21 b22 bm hr2
  have hmem : ∀ z, σ2.mem z = mem0 z := fun z => by rw [bm,am]
  refine (h2q3wv_hdr_iends hS (σ := σ2) (r := r2) (live := live) (fr := fr) (R := R) (r₁ := r₁)
    (qw := qw) (wid := wid) (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols)
    (S := Tw+Tw) (A := h2q3wvAnch Mi) (cap := Mi+Mi-h2q3wvAnch Mi) (mem0 := mem0)
    b1 b2 b3 b8 b18 b19 b20 b21 b22 m2 m3 m4 m5 m6 m7 (fun i h1 h2 => lv i (by omega) h2)
    (fun z hz => hr2 (hr1 hz)) (fun z _ => hmem z) hR8 hsp
    (T := h2q3wvTime Tw - (22*Tw+200) - (40*Tw+200)) ?_)
  unfold h2q3wvTime; omega

end Run

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictWordsVStage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the stage `frontierH2Q3W_desc`

`frontierH2Q3W_desc_done : type_of% @frontierH2Q3W_desc`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wvNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wvNeed_poly : PolyNeedN h2q3wvNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

/-- The anchor of the native stage is the anchor of the dictionary. -/
theorem h2q3wv_anch (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2q3wvAnch (mid x hp) = h2q3wAnchor 8024864471460624 (10^17) 0 x hp := by
  unfold h2q3wvAnch h2q3wAnchor
  have e1 : (10:ℕ)^17 = 100000000000000000 := by norm_num
  rw [e1]
  congr 1
  omega

theorem h2q3wv_cap (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    mid x hp + mid x hp - h2q3wvAnch (mid x hp) = h2q3wCap x hp := by
  rw [h2q3wd_cap_done x hp,h2q3wv_anch]
  unfold h2q3wAnchor
  have e1 : (10:ℕ)^17 = 100000000000000000 := by norm_num
  rw [e1]
  have e2 : (mid x hp + mid x hp) * (100000000000000000 - 8024864471460624) / 100000000000000000
      = (mid x hp + mid x hp) * 91975135528539376 / 100000000000000000 := rfl
  omega

theorem h2q3wv_seg_eq {mem : ℕ → ℤ} {r fr a₁ a₂ a₃ a₄ a₅ a₆ a₇ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℕ}
    (h : Seg mem r [(fr : ℤ),(a₁ : ℤ),(a₂ : ℤ),(a₃ : ℤ),(a₄ : ℤ),(a₅ : ℤ),(a₆ : ℤ),(a₇ : ℤ)])
    (h' : Seg mem r [(fr : ℤ),(b₁ : ℤ),(b₂ : ℤ),(b₃ : ℤ),(b₄ : ℤ),(b₅ : ℤ),(b₆ : ℤ),(b₇ : ℤ)]) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ ∧ a₅ = b₅ ∧ a₆ = b₆ ∧ a₇ = b₇ := by
  have e : ∀ i (hi : i < 8), mem (r+i) = [(fr : ℤ),(a₁ : ℤ),(a₂ : ℤ),(a₃ : ℤ),(a₄ : ℤ),(a₅ : ℤ),
    (a₆ : ℤ),(a₇ : ℤ)][i] := fun i hi => h i hi
  have e' : ∀ i (hi : i < 8), mem (r+i) = [(fr : ℤ),(b₁ : ℤ),(b₂ : ℤ),(b₃ : ℤ),(b₄ : ℤ),(b₅ : ℤ),
    (b₆ : ℤ),(b₇ : ℤ)][i] := fun i hi => h' i hi
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h1 : ((a₁ : ℕ) : ℤ) = (b₁ : ℤ) := (e 1 (by norm_num)).symm.trans (e' 1 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₂ : ℕ) : ℤ) = (b₂ : ℤ) := (e 2 (by norm_num)).symm.trans (e' 2 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₃ : ℕ) : ℤ) = (b₃ : ℤ) := (e 3 (by norm_num)).symm.trans (e' 3 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₄ : ℕ) : ℤ) = (b₄ : ℤ) := (e 4 (by norm_num)).symm.trans (e' 4 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₅ : ℕ) : ℤ) = (b₅ : ℤ) := (e 5 (by norm_num)).symm.trans (e' 5 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₆ : ℕ) : ℤ) = (b₆ : ℤ) := (e 6 (by norm_num)).symm.trans (e' 6 (by norm_num))
    exact_mod_cast h1
  · have h1 : ((a₇ : ℕ) : ℤ) = (b₇ : ℤ) := (e 7 (by norm_num)).symm.trans (e' 7 (by norm_num))
    exact_mod_cast h1

theorem h2q3wv_clk (len mid T Lq c : ℕ) (hT : T ≤ 11*mid) (hL : mid+1 ≤ Lq) (hc : 1 ≤ c) :
    120*T+1200 ≤ 3000*((len+1)*(Lq^2*c)) := by
  have h5 : Lq ≤ Lq^2 := Nat.le_self_pow (by norm_num) Lq
  have h6 : 1 ≤ Lq := by omega
  have h7 : Lq^2*1 ≤ Lq^2*c := Nat.mul_le_mul_left _ hc
  have h8 : 1*(Lq^2*c) ≤ (len+1)*(Lq^2*c) := Nat.mul_le_mul_right _ (by omega)
  have h9 : Lq^2*c ≤ (len+1)*(Lq^2*c) := Nat.le_mul_of_pos_left _ (by omega)
  linarith only [hT,hL,h5,h6,h7,h8,h9]

set_option maxHeartbeats 16000000 in
theorem h2q3wv_stage (ps : PlanStage) (Q : H2MDictReq) (hC : H2Q3WCountHyp Q) :
    Nonempty (H2QStage (H2Q3WTags Q ps) (H2Q3DWords Q ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wvLib
    entry := 0
    K := 3000*Cenv+1
    N := Nenv
    g := fun pars => 3000*l2LayEnv 2 pars+1
    need := h2q3wvNeed
    need_poly := h2q3wvNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hClog,hCeil,hPd⟩ := h2q3wvLib_get hInst
  have hPre' := hPre
  obtain ⟨r₁,qw,wid,reqT,jobT,tags,cols,hHead,-⟩ := hPre
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wvNeed] at this; omega
  obtain ⟨-,hWM,hMW,h4M,h2T,-,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,-,-⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hOut' : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hSS : h2QSites x hp = pcW x hp+pcW x hp := by unfold h2QSites; omega
  have hrfr' : r+8 ≤ fr := by simpa using hrfr
  have hS : Std lim := ⟨hsw,by
    have : 2^132 ≤ (2*x.n)^132 := Nat.pow_le_pow_left (by omega) 132
    have h' : ((2^132 : ℕ) : ℤ) ≤ (2*x.n : ℤ)^132 := by exact_mod_cast this
    have : (100 : ℤ) ≤ ((2^132 : ℕ) : ℤ) := by norm_num
    omega⟩
  -- sizes
  have hM2n : mid x hp ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4M
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wi_get_le pars 0
  have hPB : 2*pcW x hp+15 ≤ polyBound 24 5 pars := by
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q' at hQ
    have q5 : x.n^5 ≤ Q'^5 := Nat.pow_le_pow_left (by omega) 5
    have q1 : x.n ≤ x.n^5 := Nat.le_self_pow (by norm_num) _
    have q0 : 1 ≤ x.n^5 := Nat.one_le_pow _ _ hn
    omega
  have hsp : fr+10+(pcW x hp+pcW x hp)+5 ≤ lim.space := by omega
  have hP4 : 2*x.n ≤ (2*x.n)^4 := by
    calc 2*x.n = (2*x.n)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  set P4 := (2*x.n)^4 with hP4d
  have hBw : ((4*100000000000000000*P4 : ℕ) : ℤ) ≤ lim.word := by
    have h59 : 4*100000000000000000 ≤ (2*x.n)^59 :=
      calc 4*100000000000000000 ≤ 2^59 := by norm_num
        _ ≤ (2*x.n)^59 := Nat.pow_le_pow_left (by omega) 59
    have : 4*100000000000000000*P4 ≤ (2*x.n)^132 :=
      calc 4*100000000000000000*P4 ≤ (2*x.n)^59*(2*x.n)^4 := Nat.mul_le_mul h59 le_rfl
        _ = (2*x.n)^63 := by rw [← pow_add]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : ((4*100000000000000000*P4 : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2 ⊢
    exact h2.trans hWord
  have hW : ((4*(100000000000000000*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hBw
    exact_mod_cast (by omega : 4*(100000000000000000*2^pcW x hp) ≤ 4*100000000000000000*P4)
  -- the input record
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = qw := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = wid := by simpa using hSeg 3 (by simp)
  have m4 : mem (r+4) = reqT := by simpa using hSeg 4 (by simp)
  have m5 : mem (r+5) = jobT := by simpa using hSeg 5 (by simp)
  have m6 : mem (r+6) = tags := by simpa using hSeg 6 (by simp)
  have m7 : mem (r+7) = cols := by simpa using hSeg 7 (by simp)
  have f1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lv : ∀ i, 1 ≤ i → i ≤ 7 → ((r+i : ℕ) : ℤ) ∈ live := fun i h1 h2 => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have hRun := h2q3wv_run (b := b) (R := r) (fr := fr) (r₁ := r₁) (ctx := ctx) (qw := qw) (wid := wid)
    (reqT := reqT) (jobT := jobT) (tags := tags) (cols := cols) (mem0 := mem) (live := live)
    (P := P) (d := d) (s := x.s) (p := x.p) (Mi := mid x hp) (Tw := pcW x hp)
    (Bb := 4*100000000000000000*P4) hClog hCeil hPd hD hS rfl hTiff hMW hBw
    (by omega) (by omega) (by omega) (by omega) hW m1 f1 c5 c6 m2 m3 m4 m5 m6 m7 lv lr₁
    (lc 5 (by norm_num)) (lc 6 (by norm_num)) hrfr' (by omega) (by omega) hsp
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,hsub,hOutRun⟩ := hRun
  have hOutR := hOutRun
  rw [h2q3wv_cap x hp,← hSS] at hOutRun
  have hrec := hOutR.2.1
  have hspn := hOutR.2.2
  refine ⟨_,by simpa using hE,σ',t,live',fr+10+(pcW x hp+pcW x hp),
    fr+10+(pcW x hp+pcW x hp)+5,?_,hExec,o0,by omega,by omega,?_,
    (by have h := hrec 0 (by simp); rw [Nat.add_zero] at h; exact h),
    (by have h := h2q3wv_span hspn (i := 10+(pcW x hp+pcW x hp)) (by omega)
        rw [show fr+(10+(pcW x hp+pcW x hp)) = fr+10+(pcW x hp+pcW x hp) by omega] at h
        exact h),okeep,?_⟩
  · -- the clock
    have hc := lowChannelCount_pos (mid x hp)
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 3000*l2LayEnv 2 pars := by
      have := h2q3wv_clk x.len (mid x hp) (pcW x hp) (Nat.log 2 x.n+mid x hp+1)
        (lowChannelCount (mid x hp)) hWM (by omega) hc
      rw [hEq]
      exact le_trans ht (by unfold h2q3wvTime; exact this)
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 3000*l2LayEnv 2 pars ≤ (3000*Cenv+1)*(h2Env pars+1) := by
        have := Nat.mul_le_mul_left 3000 hb
        linarith only [this, Nat.zero_le (h2Env pars+1)]
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · show fr+10+(pcW x hp+pcW x hp)+5 ≤ fr+polyBound 24 5 pars
    omega
  · -- the postcondition
    have hP := h2q3wv_post ps Q hC lim x hp hn source plan b hb mem σ'.mem live live' r fr
      (h2q3wvAnch (mid x hp)) (h2q3wv_anch x hp) hPre' okeep hsub
      (fun r₁' qw' wid' reqT' jobT' tags' cols' hseg => by
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h2q3wv_seg_eq hSeg hseg
        exact hOutRun)
    rw [hSS] at hP
    exact hP

/-- `frontierH2Q3W_desc`, proved. -/
theorem frontierH2Q3W_desc_done : type_of% @frontierH2Q3W_desc :=
  fun aNum aDen N₁ ps Q hA hC => h2q3wv_stage ps Q hC

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3W_desc_done

end

/-! ### merged from `FrontierH2_Q3_MargM2MainMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the memory of a tick state through the blocks of a tick
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m2put_zero (μ : ℕ → ℤ) (a n : ℕ) (f : ℕ → ℕ) : m2put (m3zeroMem μ a n) a n f = m2put μ a n f := by
  funext z; simp only [m2put, m3zeroMem]; split_ifs <;> simp_all

theorem m2put_m2Mem (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S T : TkS) (l : ℕ → ℕ)
    (hl : T.lam = l) (hr : T.ridx = S.ridx) (hrw : T.rows = S.rows) :
    m2put (m2Mem μ0 bw lamA n F S) lamA n l = m2Mem μ0 bw lamA n F T := by
  funext z
  simp only [m2put, m2Mem, hl, hr, hrw]
  by_cases h : lamA ≤ z ∧ z < lamA+n
  · simp [h]
  · simp [h]

theorem m2Mem_rows (μ0 : ℕ → ℤ) (bw count n F : ℕ) (S T : TkS) (g : ℕ) (hg : g ≤ 1)
    (hgr : g = 1 → S.ridx < count) (hr : S.ridx ≤ count) (part : ℕ → ℕ)
    (hl : T.lam = S.lam) (hri : T.ridx = S.ridx + g)
    (hrw : T.rows = if g = 1 then (fun z => if S.ridx*F ≤ z ∧ z < S.ridx*F+F
        then h2q3m2RwIt part S.lam n (n*g) (z - S.ridx*F) else S.rows z) else S.rows)
    :
    m2put (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g) (h2q3m2RwIt part S.lam n (n*g)) =
      m2Mem μ0 bw (bw+count*F) n F T := by
  funext z
  simp only [m2put, m2Mem, hl, hri, hrw]
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
  · simp
  · have h1 := hgr rfl
    have h2 : (S.ridx+1)*F = S.ridx*F + F := by ring
    simp only [if_true, mul_one, one_mul, h2]
    by_cases hz1 : bw+count*F ≤ z ∧ z < bw+count*F+n
    · have : ¬ (bw + S.ridx*F ≤ z ∧ z < bw + S.ridx*F + F) := by
        have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
        intro h; nlinarith [h.2]
      simp [hz1, this]
    · by_cases hz2 : bw + S.ridx*F ≤ z ∧ z < bw + S.ridx*F + F
      · have : z < bw+count*F := by
          have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
          nlinarith [hz2.2]
        simp [hz1, hz2, show bw ≤ z by omega, show z < bw + (S.ridx*F+F) by omega,
          show S.ridx*F ≤ z - bw by omega, show z - bw < S.ridx*F+F by omega, show z - bw - S.ridx*F = z - (bw+S.ridx*F) by omega]
      · by_cases hz3 : bw ≤ z ∧ z < bw + S.ridx*F
        · simp [hz1, hz2, hz3, show bw ≤ z ∧ z < bw + (S.ridx*F+F) by omega,
            show ¬ (S.ridx*F ≤ z - bw) by omega]
        · simp [hz1, hz2, hz3, show ¬ (bw ≤ z ∧ z < bw + (S.ridx*F+F)) by omega]

theorem m2_lamM_mem (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S : TkS) (k : ℕ) (hk : k < n) :
    h2q3m2LamM (m2Mem μ0 bw lamA n F S) lamA k = S.lam k := by
  simp [h2q3m2LamM, m2Mem, hk]

theorem m2_posStage (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (T : TkS) (c : ℕ) (hc : c ≤ n) :
    m2put (m2Mem μ0 bw lamA n F T) lamA n (h2q3m2PosIt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) c).1 =
      m2Mem μ0 bw lamA n F { T with lam := (h2q3m2PosIt T.lam c).1 } := by
  rw [m2put_congr _ lamA n _ (h2q3m2PosIt T.lam c).1 (fun k hk =>
    ((h2q3m2PosIt_cong n _ T.lam (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) c hc).2 k hk))]
  exact m2put_m2Mem μ0 bw lamA n F T _ _ rfl rfl rfl

theorem m2_csStage (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (T : TkS) (c : ℕ) (hc : c ≤ n) :
    m2put (m2Mem μ0 bw lamA n F T) lamA n (h2q3m2CsIt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) c).1 =
      m2Mem μ0 bw lamA n F { T with lam := (h2q3m2CsIt T.lam c).1 } := by
  rw [m2put_congr _ lamA n _ (h2q3m2CsIt T.lam c).1 (fun k hk =>
    ((h2q3m2CsIt_cong n _ T.lam (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) c hc).2 k hk))]
  exact m2put_m2Mem μ0 bw lamA n F T _ _ rfl rfl rfl

theorem m2_zwStage (μ0 : ℕ → ℤ) (bw count n F pt : ℕ) (S T : TkS) (g : ℕ) (part : ℕ → ℕ) (hg : g ≤ 1)
    (hgr : g = 1 → S.ridx < count) (hr : S.ridx ≤ count) (hpt : pt + n ≤ bw)
    (hpart : ∀ k < n, μ0 (pt+k) = (part k : ℕ))
    (hl : T.lam = S.lam) (hri : T.ridx = S.ridx + g)
    (hrw : T.rows = if g = 1 then (fun z => if S.ridx*F ≤ z ∧ z < S.ridx*F+F
        then h2q3m2RwIt part S.lam n (n*g) (z - S.ridx*F) else S.rows z) else S.rows) :
    m2put (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) (bw + S.ridx*F) (F*g)
      (h2q3m2RwIt (h2q3m2LamM (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) pt)
        (h2q3m2LamM (m3zeroMem (m2Mem μ0 bw (bw+count*F) n F S) (bw + S.ridx*F) (F*g)) (bw+count*F))
        n (n*g)) = m2Mem μ0 bw (bw+count*F) n F T := by
  rw [m2put_zero]
  rw [← m2Mem_rows μ0 bw count n F S T g hg hgr hr part hl hri hrw]
  have hng : n*g ≤ n := by nlinarith
  refine m2put_congr _ _ _ _ _ (fun k hk => ?_)
  refine congrFun (h2q3m2RwIt_cong n _ part _ S.lam (fun k hk => ?_) (fun k hk => ?_) (n*g) hng) k
  · simp only [h2q3m2LamM, m3zeroMem, m2Mem]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hpart k hk]; simp
  · simp only [h2q3m2LamM, m3zeroMem, m2Mem]
    have : ¬ (bw + S.ridx*F ≤ bw+count*F+k ∧ bw+count*F+k < bw + S.ridx*F + F*g) := by
      rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
      · simp
      · have h1 := hgr rfl
        have : (S.ridx+1)*F ≤ count*F := Nat.mul_le_mul_right _ h1
        intro h; nlinarith [h.2]
    rw [if_neg this, if_pos (by omega)]; simp

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2MainRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): what each call block of a tick does (as a state transformer)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (b : ℕ) (s : SlSt)

theorem m2Z_run : smRun (m2E b) (h2q3m2MnZ b) s =
    ⟨Function.update s.ρ 24 (s.ρ 22), m3zeroMem s.μ (s.ρ 22) (s.ρ 23), s.r ∪ m3cells (s.ρ 22) (s.ρ 23)⟩ := by
  simp [smRun, h2q3m2MnZ, Sm.step, slEv, m2E]

theorem m2W_run : smRun (m2E b) (h2q3m2MnW b) s =
    ⟨Function.update s.ρ 24 (s.ρ 15), m2put s.μ (s.ρ 22) (s.ρ 23)
      (h2q3m2RwIt (h2q3m2LamM s.μ (s.ρ 14)) (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8) (s.ρ 8 * s.ρ 21)), s.r⟩ := by
  simp [smRun, h2q3m2MnW, Sm.step, slEv, m2E]

theorem m2P_run : smRun (m2E b) (h2q3m2MnP b) s =
    ⟨Function.update (Function.update s.ρ 25 ((1 - (h2q3m2PosIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 21)).2) * s.ρ 21)) 19
      (s.ρ 19 + s.ρ 21),
     m2put s.μ (s.ρ 15) (s.ρ 8) (h2q3m2PosIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 21)).1, s.r⟩ := by
  simp [smRun, h2q3m2MnP, Sm.step, slEv, m2E, Function.update_apply]

theorem m2C_run : smRun (m2E b) (h2q3m2MnC b) s =
    ⟨Function.update s.ρ 26 ((1 - (h2q3m2CsIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 18)).2) * s.ρ 18),
     m2put s.μ (s.ρ 15) (s.ρ 8) (h2q3m2CsIt (h2q3m2LamM s.μ (s.ρ 15)) (s.ρ 8 * s.ρ 18)).1, s.r⟩ := by
  simp [smRun, h2q3m2MnC, Sm.step, slEv, m2E, Function.update_apply]

theorem m2V_run : smRun (m2E b) (h2q3m2MnV b) s =
    ⟨Function.update s.ρ 27 (h2q3m2VlVal s.μ (s.ρ 15) (s.ρ 10) (s.ρ 11) (s.ρ 8) (s.ρ 9 * s.ρ 18)), s.μ, s.r⟩ := by
  simp [smRun, h2q3m2MnV, Sm.step, slEv, m2E, Function.update_apply]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2MainStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): one tick of `Main`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The tick parameters of a configuration. -/
def m2P (μ0 : ℕ → ℤ) (st ct n nG F count : ℕ) (part : ℕ → ℕ) : TkP :=
  ⟨n, F, count, part, fun lam => decide (∀ g < nG, h2q3m2Cnt lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g)⟩

/-- The invariant of the loop. -/
def M2Inv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (S : TkS) (s : SlSt) : Prop :=
  s.ρ 2 = bw ∧ s.ρ 7 = count ∧ s.ρ 8 = n ∧ s.ρ 9 = nG ∧ s.ρ 10 = st ∧ s.ρ 11 = ct ∧ s.ρ 12 = F ∧
  s.ρ 14 = pt ∧ s.ρ 15 = bw+count*F ∧ s.ρ 17 = S.em ∧ s.ρ 18 = S.se ∧ s.ρ 19 = S.ridx ∧
  s.μ = m2Mem μ0 bw (bw+count*F) n F S ∧
  r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s.r

theorem m3cells_add (a n m : ℕ) : m3cells a (n+m) ⊆ m3cells a n ∪ m3cells (a+n) m := by
  intro z hz
  simp only [m3cells, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
  omega

theorem m2_g_eq (p : TkP) (S : TkS) :
    (if S.em = 1 then (if p.count < S.ridx+1 then 0 else 1) else 0) = p.g S := by
  simp only [TkP.g]; split_ifs <;> first | rfl | omega

theorem smCost_append' (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smCost, smRun, smCost_append' E l l2, add_assoc]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (b : ℕ)

/-- The cells of a configuration are read through the tick memory. -/
theorem m2Mem_low (μ0 : ℕ → ℤ) (bw lamA n F : ℕ) (S : TkS) (z : ℕ) (hz : z < bw) (hb : bw ≤ lamA) :
    m2Mem μ0 bw lamA n F S z = μ0 z := by
  simp only [m2Mem]; rw [if_neg (by omega), if_neg (by omega)]

theorem m2_tick_ZW (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (hcB : count + 1 ≤ B)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S)
    (s1 : SlSt) (g : ℕ) (hg : g = (m2P μ0 st ct n nG F count part).g S)
    (h22 : s1.ρ 22 = bw + S.ridx*F) (h23 : s1.ρ 23 = F*g) (h21 : s1.ρ 21 = g)
    (h15 : s1.ρ 15 = bw+count*F) (h14 : s1.ρ 14 = pt) (h8 : s1.ρ 8 = n)
    (hμ : s1.μ = m2Mem μ0 bw (bw+count*F) n F S)
    (hr : r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s1.r) :
    smOk (m2E b) lim P d B (h2q3m2MnZ b ++ h2q3m2MnW b) s1 := by
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hgr : g = 1 → S.ridx < count := by
    intro h; rw [hgd] at h; split_ifs at h with hh; exact hh.2
  have hFg : F*g ≤ F := by nlinarith
  have hFge : S.ridx*F + F*g ≤ count*F := by
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · simpa using Nat.mul_le_mul_right F gr
    · have := Nat.mul_le_mul_right F (hgr rfl); nlinarith
  have hFB : F ≤ B := by have := cfg.Fn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hFgB : ((F*g : ℕ) : ℤ) ≤ lim.word := by
    have h1 : F*g ≤ B := by omega
    have h2 : ((F*g : ℕ) : ℤ) ≤ B := by exact_mod_cast h1
    linarith
  rw [smOk_append]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · exact m2ok_zero b hZ hB hd s1 22 23 24 (bw + S.ridx*F) (F*g) h22 h23
      (by nlinarith [cfg.space, cfg.spB]) cfg.spB hFgB
  · rw [m2Z_run]
    simp only [h2q3m2MnW, smOk]
    refine ⟨?_, trivial⟩
    have hr0 : r0 ⊆ s1.r := fun z hz => hr (Or.inl (Or.inl hz))
    have hrl : m3cells (bw+count*F) n ⊆ s1.r := fun z hz => hr (Or.inl (Or.inr hz))
    have hμz : ∀ z, (m3zeroMem s1.μ (s1.ρ 22) (s1.ρ 23)) z = if bw+S.ridx*F ≤ z ∧ z < bw+S.ridx*F+F*g then 0
        else m2Mem μ0 bw (bw+count*F) n F S z := by
      intro z; simp only [m3zeroMem, h22, h23, hμ]
    refine m2ok_rw b hRw hB hd _ 15 14 22 8 21 23 24 (bw+count*F) pt (bw+S.ridx*F) n g (F*g) part S.lam
      (by simp [h15]) (by simp [h14]) (by simp [h22]) (by simp [h8]) (by simp [h21]) (by simp [h23]) ?_ ?_ g4 ?_
      (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cfg.hw cfg.B5 ?_
    · intro k hk
      have := cfg.part k hk
      simp only [hμz, m2Mem_low μ0 bw (bw+count*F) n F S (pt+k) (by have := cfg.dp; omega) (by omega)]
      rw [if_neg (by have := cfg.dp; omega)]
      refine ⟨by rw [(cfg.part k hk).1], fun h1 => ?_⟩
      have := (cfg.part k hk).2
      subst h1; simpa using this
    · intro k hk
      simp only [hμz]
      have : ¬ (bw+S.ridx*F ≤ bw+count*F+k ∧ bw+count*F+k < bw+S.ridx*F+F*g) := by omega
      rw [if_neg this]; simp [m2Mem, hk]
    · intro f hf; simp only [hμz]; rw [if_pos (by omega)]
    · exact fun z hz => Or.inl (hr0 (cfg.lp hz))
    · exact fun z hz => Or.inl (hrl hz)
    · intro z hz; right; simpa [h22, h23] using hz
    · have := cfg.dp; omega
    · right; omega
    · exact cfg.sp
    · exact cfg.space.trans' (by omega)
    · nlinarith [cfg.space]
    · exact cfg.spB
    · have h2 : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
      linarith

theorem m2_tick_P (hPs : P[b+1]? = some h2q3m2Ps) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (μ0 : ℕ → ℤ) (bw count n F lamA : ℕ) (T : TkS) (g : ℕ) (hg : g ≤ 1)
    (s : SlSt) (h8 : s.ρ 8 = n) (h15 : s.ρ 15 = lamA) (h21 : s.ρ 21 = g) (h19 : s.ρ 19 + g ≤ B)
    (hlamA : lamA = bw+count*F) (hμ : s.μ = m2Mem μ0 bw lamA n F T) (g4 : ∀ k, T.lam k ≤ 4)
    (hlive : m3cells lamA n ⊆ s.r) (hsp : lamA+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) (hnB : n ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnP b) s ∧
    (smRun (m2E b) (h2q3m2MnP b) s).μ = m2Mem μ0 bw lamA n F { T with lam := (h2q3m2PosIt T.lam (n*g)).1 } ∧
    (smRun (m2E b) (h2q3m2MnP b) s).r = s.r := by
  have hlam : ∀ k < n, s.μ (lamA+k) = ((T.lam k : ℕ) : ℤ) := fun k hk => by simp [hμ, m2Mem, hk]
  refine ⟨?_, ?_, by simp [m2P_run, smRun]⟩
  · simp only [h2q3m2MnP, smOk]
    refine ⟨?_, ?_, trivial⟩
    · exact m2ok_ps b hPs hB hd s 15 8 21 25 lamA n g T.lam h15 h8 h21 hlam g4 hg hlive hsp hsB hB5 hn
    · simp only [Sm.step, slEv, Sm.ok, slRok, Function.update_apply]
      simp [h19, h21]
  · rw [m2P_run]
    simp only [h8, h15, h21]
    rw [hμ]
    exact m2_posStage μ0 bw lamA n F T (n*g) (by nlinarith)

theorem m2_tick_C (hCs : P[b+2]? = some h2q3m2Cs) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (μ0 : ℕ → ℤ) (bw count n F lamA : ℕ) (T : TkS) (se : ℕ) (hse : se ≤ 1)
    (s : SlSt) (h8 : s.ρ 8 = n) (h15 : s.ρ 15 = lamA) (h18 : s.ρ 18 = se)
    (hμ : s.μ = m2Mem μ0 bw lamA n F T) (g1 : se = 1 → ∀ k, T.lam k ≤ 1)
    (hlive : m3cells lamA n ⊆ s.r) (hsp : lamA+n ≤ lim.space) (hsB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hn : (n : ℤ) ≤ lim.word) (hnB : n ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnC b) s ∧
    (smRun (m2E b) (h2q3m2MnC b) s).μ = m2Mem μ0 bw lamA n F { T with lam := (h2q3m2CsIt T.lam (n*se)).1 } ∧
    (smRun (m2E b) (h2q3m2MnC b) s).r = s.r := by
  have hlam : ∀ k < n, s.μ (lamA+k) = ((T.lam k : ℕ) : ℤ) := fun k hk => by simp [hμ, m2Mem, hk]
  refine ⟨?_, ?_, by simp [m2C_run, smRun]⟩
  · simp only [h2q3m2MnC, smOk]
    exact ⟨m2ok_cs b hCs hB hd s 15 8 18 26 lamA n se T.lam h15 h8 h18 hlam g1 hse hlive hsp hsB hB5 hn, trivial⟩
  · rw [m2C_run]
    simp only [h8, h15, h18]
    rw [hμ]
    exact m2_csStage μ0 bw lamA n F T (n*se) (by nlinarith)

theorem m2_tick_V (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hCt : P[b+3]? = some h2q3m2Ct)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (T : TkS) (se : ℕ) (hse : se ≤ 1)
    (s : SlSt) (h15 : s.ρ 15 = bw+count*F) (h10 : s.ρ 10 = st) (h11 : s.ρ 11 = ct) (h8 : s.ρ 8 = n)
    (h9 : s.ρ 9 = nG) (h18 : s.ρ 18 = se)
    (hμ : s.μ = m2Mem μ0 bw (bw+count*F) n F T)
    (hr : r0 ∪ m3cells (bw+count*F) n ⊆ s.r) (hnB : n ≤ B) (hnGB : nG ≤ B) :
    smOk (m2E b) lim P d B (h2q3m2MnV b) s := by
  have hb : bw ≤ bw+count*F := by omega
  simp only [h2q3m2MnV, smOk]
  refine ⟨?_, trivial⟩
  have hr0 : r0 ⊆ s.r := fun z hz => hr (Or.inl hz)
  have h1 : ((n : ℕ) : ℤ) ≤ lim.word := by
    have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
    linarith
  have h2 : ((nG : ℕ) : ℤ) ≤ lim.word := by
    have : ((nG : ℕ) : ℤ) ≤ B := by exact_mod_cast hnGB
    linarith
  refine m2ok_vl b hVl hCt hB hd s 15 10 11 8 9 18 27 (bw+count*F) st ct n nG se h15 h10 h11 h8 h9 h18 hse
    (fun k hk => by simp [hμ, m2Mem, hk]) ?_ ?_ (fun z hz => hr (Or.inr hz))
    (fun z hz => hr0 (cfg.ls hz)) (fun z hz => hr0 (cfg.lc hz)) cfg.space cfg.ss cfg.sc cfg.spB cfg.B5 h1 h2
  · intro g hg k hk
    have : st+g*n+k < bw := by
      have : (g+1)*n ≤ nG*n := Nat.mul_le_mul_right n hg
      have := cfg.ds; nlinarith
    rw [hμ, m2Mem_low μ0 bw _ n F T _ this hb]; exact cfg.sites g hg k hk
  · intro g hg
    have : ct+g < bw := by have := cfg.dc; omega
    rw [hμ, m2Mem_low μ0 bw _ n F T _ this hb]; exact cfg.caps g hg

theorem m2_tick_ZWstate (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S)
    (s1 : SlSt) (g : ℕ) (hg : g = (m2P μ0 st ct n nG F count part).g S)
    (h22 : s1.ρ 22 = bw + S.ridx*F) (h23 : s1.ρ 23 = F*g) (h15 : s1.ρ 15 = bw+count*F) (h14 : s1.ρ 14 = pt)
    (h8 : s1.ρ 8 = n) (h21 : s1.ρ 21 = g)
    (hμ : s1.μ = m2Mem μ0 bw (bw+count*F) n F S) :
    (smRun (m2E b) (h2q3m2MnZ b ++ h2q3m2MnW b) s1).μ =
      m2Mem μ0 bw (bw+count*F) n F { tk (m2P μ0 st ct n nG F count part) S with lam := S.lam } := by
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hgr : g = 1 → S.ridx < count := by
    intro h; rw [hgd] at h; split_ifs at h with hh; exact hh.2
  rw [smRun_append, m2Z_run, m2W_run]
  simp (config := {decide := true}) only [h22, h23, h15, h14, h8, h21, Function.update_apply, hμ, if_false]
  exact m2_zwStage μ0 bw count n F pt S _ g part hg01 hgr gr cfg.dp (fun k hk => (cfg.part k hk).1) rfl
    (by subst hg; rfl) (by subst hg; rfl)

theorem h2q3m2Cnt_cong (lam lam' sv sv' : ℕ → ℕ) (n : ℕ) (hl : ∀ k < n, lam k = lam' k)
    (hs : ∀ k < n, sv k = sv' k) : h2q3m2Cnt lam sv n = h2q3m2Cnt lam' sv' n := by
  unfold h2q3m2Cnt
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk := Finset.mem_range.mp hk
  rw [hl k hk, hs k hk]

theorem m2_vl_val (μ0 : ℕ → ℤ) (bw lamA n F st ct nG : ℕ) (T : TkS) (hb : bw ≤ lamA)
    (hds : st + nG*n ≤ bw) (hdc : ct + nG ≤ bw) :
    h2q3m2VlVal (m2Mem μ0 bw lamA n F T) lamA st ct n nG =
      if (∀ g < nG, h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g) then 1 else 0 := by
  unfold h2q3m2VlVal
  have hgood : ∀ g < nG, h2q3m2Good (m2Mem μ0 bw lamA n F T) lamA st ct n g ↔
      h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g := by
    intro g hg
    unfold h2q3m2Good
    have e1 : h2q3m2Cnt (h2q3m2LamM (m2Mem μ0 bw lamA n F T) lamA) (h2q3m2SvRow (m2Mem μ0 bw lamA n F T) st n g) n =
        h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n := by
      refine h2q3m2Cnt_cong _ _ _ _ n (fun k hk => m2_lamM_mem μ0 bw lamA n F T k hk) (fun k hk => ?_)
      have : st + g*n + k < bw := by
        have : (g+1)*n ≤ nG*n := Nat.mul_le_mul_right n hg
        nlinarith
      simp only [h2q3m2SvRow]; rw [m2Mem_low μ0 bw lamA n F T _ this hb]
    have e2 : h2q3m2CapM (m2Mem μ0 bw lamA n F T) ct g = h2q3m2CapM μ0 ct g := by
      have : ct + g < bw := by omega
      simp only [h2q3m2CapM]; rw [m2Mem_low μ0 bw lamA n F T _ this hb]
    rw [e1, e2]
  by_cases h : ∀ g < nG, h2q3m2Cnt T.lam (h2q3m2SvRow μ0 st n g) n ≤ h2q3m2CapM μ0 ct g
  · rw [if_pos h, if_pos]; exact fun g hg => (hgood g hg).2 (h g hg)
  · rw [if_neg h, if_neg]; intro h'; exact h fun g hg => (hgood g hg).1 (h' g hg)

set_option maxHeartbeats 1600000 in
theorem m2_tick (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (bw count n nG st ct F pt : ℕ) (part : ℕ → ℕ)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F pt part) (hcB : count + 1 ≤ B)
    (S : TkS) (hG : TkG (m2P μ0 st ct n nG F count part) S) (s : SlSt)
    (hI : M2Inv μ0 r0 bw count n nG st ct F pt S s) :
    smOk (m2E b) lim P d B (h2q3m2MnBody b) s ∧ smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 ∧
    M2Inv μ0 r0 bw count n nG st ct F pt (tk (m2P μ0 st ct n nG F count part) S) (smRun (m2E b) (h2q3m2MnBody b) s) := by
  obtain ⟨i2, i7, i8, i9, i10, i11, i12, i14, i15, i17, i18, i19, iμ, ir⟩ := hI
  have hFB : F ≤ B := by have := cfg.Fn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hnGB : nG ≤ B := by have := cfg.nGn; have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  obtain ⟨g4, gem, gse, gsum, g1, gr0, gz⟩ := hG
  have gr : S.ridx ≤ count := gr0
  set p := m2P μ0 st ct n nG F count part with hp
  have hG : TkG p S := ⟨g4, gem, gse, gsum, g1, gr0, gz⟩
  obtain ⟨a21, a22, a23, aoth, aμ, ar⟩ := m2A_run (m2E b) s bw count F S.em S.ridx i2 i7 i12 i17 i19 gem
  have hgq : (if S.em = 1 then (if count < S.ridx+1 then 0 else 1) else 0) = p.g S := m2_g_eq p S
  rw [hgq] at a21 a23
  set g := p.g S with hg
  set s1 := smRun (m2E b) h2q3m2MnA s with hs1
  have hB4 : 4 ≤ B := by have := cfg.B5; omega
  obtain ⟨okA, costA⟩ := m2A_ok (m2E b) (lim := lim) (P := P) (d := d) (B := B) s bw count F S.em S.ridx i2 i7 i12 i17 i19
    (by omega) (by omega) (by have := cfg.spB; have := cfg.space; nlinarith) hFB (by omega) gem
  have hgd : g = if S.em = 1 ∧ S.ridx < count then 1 else 0 := hg
  have hg01 : g ≤ 1 := by rw [hgd]; split_ifs <;> omega
  have hs1ρ : ∀ x, x ≠ 21 → x ≠ 22 → x ≠ 23 → s1.ρ x = s.ρ x := fun x h1 h2 h3 => aoth x h1 h2 h3
  have hr1 : r0 ∪ m3cells (bw+count*F) n ∪ m3cells bw (S.ridx*F) ⊆ s1.r := by rw [hs1, ar]; exact ir
  have hμ1 : s1.μ = m2Mem μ0 bw (bw+count*F) n F S := by rw [hs1, aμ]; exact iμ
  have hZWok := m2_tick_ZW (lim := lim) (P := P) (d := d) (B := B) b hZ hRw hB (by omega) μ0 r0 bw count n nG st ct F pt part
    cfg hcB S hG s1 g hg a22 a23 a21
    (by rw [hs1ρ 15 (by omega) (by omega) (by omega), i15]) (by rw [hs1ρ 14 (by omega) (by omega) (by omega), i14])
    (by rw [hs1ρ 8 (by omega) (by omega) (by omega), i8]) hμ1 hr1
  have hZWst := m2_tick_ZWstate (lim := lim) (P := P) (B := B) b hZ hRw μ0 r0 bw count n nG st ct F pt part
    cfg S hG s1 g hg a22 a23 (by rw [hs1ρ 15 (by omega) (by omega) (by omega), i15])
    (by rw [hs1ρ 14 (by omega) (by omega) (by omega), i14]) (by rw [hs1ρ 8 (by omega) (by omega) (by omega), i8]) a21 hμ1
  have hbody : h2q3m2MnBody b = h2q3m2MnA ++ ((h2q3m2MnZ b ++ h2q3m2MnW b) ++ (h2q3m2MnP b ++ (h2q3m2MnC b ++
      (h2q3m2MnV b ++ h2q3m2MnU)))) := by simp [h2q3m2MnBody, List.append_assoc]
  set T : TkS := { tk p S with lam := S.lam } with hT
  set s3 := smRun (m2E b) (h2q3m2MnZ b ++ h2q3m2MnW b) s1 with hs3
  have hs3ρ : ∀ x, x ≠ 24 → s3.ρ x = s1.ρ x := by
    intro x hx; rw [hs3, smRun_append, m2Z_run, m2W_run]; simp [Function.update_apply, hx]
  have hs3r : s1.r ⊆ s3.r := by
    rw [hs3, smRun_append, m2Z_run, m2W_run]; exact Set.subset_union_left
  have h3_8 : s3.ρ 8 = n := by rw [hs3ρ 8 (by omega), hs1ρ 8 (by omega) (by omega) (by omega), i8]
  have h3_15 : s3.ρ 15 = bw+count*F := by rw [hs3ρ 15 (by omega), hs1ρ 15 (by omega) (by omega) (by omega), i15]
  have h3_18 : s3.ρ 18 = S.se := by rw [hs3ρ 18 (by omega), hs1ρ 18 (by omega) (by omega) (by omega), i18]
  have h3_19 : s3.ρ 19 = S.ridx := by rw [hs3ρ 19 (by omega), hs1ρ 19 (by omega) (by omega) (by omega), i19]
  have h3_21 : s3.ρ 21 = g := by rw [hs3ρ 21 (by omega), a21]
  have hPok := m2_tick_P (lim := lim) (P := P) (d := d) (B := B) b hPs hB (by omega) μ0 bw count n F (bw+count*F) T g hg01 s3
    h3_8 h3_15 h3_21 (by rw [h3_19]; have : g ≤ 1 := hg01; omega) rfl hZWst g4
    (fun z hz => hs3r (hr1 (Or.inl (Or.inr hz)))) cfg.space cfg.spB cfg.B5
    (by have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
        linarith) hnB
  obtain ⟨hPok1, hPμ, hPr⟩ := hPok
  set s4 := smRun (m2E b) (h2q3m2MnP b) s3 with hs4
  have hs4ρ : ∀ x, x ≠ 25 → x ≠ 19 → s4.ρ x = s3.ρ x := by
    intro x h1 h2; rw [hs4, m2P_run]; simp [Function.update_apply, h1, h2]
  have h4_25 : s4.ρ 25 = (1 - (h2q3m2PosIt (h2q3m2LamM s3.μ (s3.ρ 15)) (s3.ρ 8 * s3.ρ 21)).2) * s3.ρ 21 := by
    rw [hs4, m2P_run]; simp [Function.update_apply]
  have h4_19 : s4.ρ 19 = S.ridx + g := by rw [hs4, m2P_run]; simp [Function.update_apply, h3_19, h3_21]
  set T1 : TkS := { T with lam := (h2q3m2PosIt T.lam (n*g)).1 } with hT1
  have h4_8 : s4.ρ 8 = n := by rw [hs4ρ 8 (by omega) (by omega), h3_8]
  have h4_15 : s4.ρ 15 = bw+count*F := by rw [hs4ρ 15 (by omega) (by omega), h3_15]
  have h4_18 : s4.ρ 18 = S.se := by rw [hs4ρ 18 (by omega) (by omega), h3_18]
  have hse1 : S.se = 1 → ∀ k, T1.lam k ≤ 1 := by
    intro h k
    have he : S.em = 0 := by omega
    have : g = 0 := by rw [hgd]; simp [he]
    simp only [hT1, hT, this, mul_zero, h2q3m2PosIt]
    exact g1 h k
  have hCok := m2_tick_C (lim := lim) (P := P) (d := d) (B := B) b hCs hB (by omega) μ0 bw count n F (bw+count*F) T1 S.se gse
    s4 h4_8 h4_15 h4_18 hPμ hse1 (by rw [hs4, hPr]; exact fun z hz => hs3r (hr1 (Or.inl (Or.inr hz)))) cfg.space cfg.spB cfg.B5
    (by have : ((n : ℕ) : ℤ) ≤ B := by exact_mod_cast hnB
        linarith) hnB
  obtain ⟨hCok1, hCμ, hCr⟩ := hCok
  set s5 := smRun (m2E b) (h2q3m2MnC b) s4 with hs5
  set T2 : TkS := { T1 with lam := (h2q3m2CsIt T1.lam (n*S.se)).1 } with hT2
  have hs5ρ : ∀ x, x ≠ 26 → s5.ρ x = s4.ρ x := by
    intro x h1; rw [hs5, m2C_run]; simp [Function.update_apply, h1]
  have h5_26 : s5.ρ 26 = (1 - (h2q3m2CsIt (h2q3m2LamM s4.μ (s4.ρ 15)) (s4.ρ 8 * s4.ρ 18)).2) * s4.ρ 18 := by
    rw [hs5, m2C_run]; simp [Function.update_apply]
  have hVok := m2_tick_V (lim := lim) (P := P) (d := d) (B := B) b hVl hCt hB hd μ0 r0 bw count n nG st ct F pt part cfg T2 S.se gse
    s5 (by rw [hs5ρ 15 (by omega), h4_15]) (by rw [hs5ρ 10 (by omega), hs4ρ 10 (by omega) (by omega), hs3ρ 10 (by omega),
      hs1ρ 10 (by omega) (by omega) (by omega), i10])
    (by rw [hs5ρ 11 (by omega), hs4ρ 11 (by omega) (by omega), hs3ρ 11 (by omega),
      hs1ρ 11 (by omega) (by omega) (by omega), i11]) (by rw [hs5ρ 8 (by omega), h4_8])
    (by rw [hs5ρ 9 (by omega), hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega),
      hs1ρ 9 (by omega) (by omega) (by omega), i9]) (by rw [hs5ρ 18 (by omega), h4_18]) hCμ
    (by rw [hs5, hCr, hs4, hPr]; exact fun z hz => hs3r (hr1 (by
          rcases hz with hz | hz
          · exact Or.inl (Or.inl hz)
          · exact Or.inl (Or.inr hz)))) hnB hnGB
  set s6 := smRun (m2E b) (h2q3m2MnV b) s5 with hs6
  have hs6ρ : ∀ x, x ≠ 27 → s6.ρ x = s5.ρ x := by
    intro x h1; rw [hs6, m2V_run]; simp [Function.update_apply, h1]
  have hs6μ : s6.μ = s5.μ := by rw [hs6, m2V_run]
  have hs6r : s6.r = s5.r := by rw [hs6, m2V_run]
  have h6_27 : s6.ρ 27 = h2q3m2VlVal s5.μ (s5.ρ 15) (s5.ρ 10) (s5.ρ 11) (s5.ρ 8) (s5.ρ 9 * s5.ρ 18) := by
    rw [hs6, m2V_run]; simp [Function.update_apply]
  have hs5μ : s5.μ = m2Mem μ0 bw (bw+count*F) n F T2 := hCμ
  have hsd := cfg.ds
  have hdc := cfg.dc
  -- the numbers of the tick
  have hl3 : ∀ k < n, h2q3m2LamM s3.μ (s3.ρ 15) k = S.lam k := by
    intro k hk; rw [h3_15, hZWst]; exact m2_lamM_mem μ0 bw _ n F _ k hk
  have hng : n*g ≤ n := (Nat.mul_le_mul_left n hg01).trans (le_of_eq (mul_one n))
  have hl4 : ∀ k < n, h2q3m2LamM s4.μ (bw+count*F) k = (h2q3m2PosIt S.lam (n*g)).1 k := by
    intro k hk; rw [hPμ]; exact m2_lamM_mem μ0 bw _ n F T1 k hk
  have e25 : s6.ρ 25 = (1 - (h2q3m2PosIt S.lam (n*g)).2) * g := by
    rw [hs6ρ 25 (by omega), hs5ρ 25 (by omega), h4_25, h3_21, h3_8]
    have := (h2q3m2PosIt_cong n _ S.lam hl3 (n*g) hng).1
    rw [h3_8] at *; rw [this]
  have hnse : n*S.se ≤ n := (Nat.mul_le_mul_left n gse).trans (le_of_eq (mul_one n))
  have e26 : s6.ρ 26 = (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) * S.se := by
    rw [hs6ρ 26 (by omega), h5_26, h4_15, h4_8, h4_18]
    have := (h2q3m2CsIt_cong n (h2q3m2LamM s4.μ (bw+count*F)) (h2q3m2PosIt S.lam (n*g)).1 hl4 (n*S.se) hnse).1
    rw [this]
  have hv1 : h2q3m2VlVal s5.μ (s5.ρ 15) (s5.ρ 10) (s5.ρ 11) (s5.ρ 8) (s5.ρ 9 * s5.ρ 18) ≤ 1 := by
    unfold h2q3m2VlVal; split_ifs <;> omega
  have e27 : S.se = 1 → s6.ρ 27 = if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0 := by
    intro hse
    rw [h6_27, hs5μ, hs5ρ 15 (by omega), h4_15, hs5ρ 10 (by omega), hs4ρ 10 (by omega) (by omega), hs3ρ 10 (by omega),
      hs1ρ 10 (by omega) (by omega) (by omega), i10, hs5ρ 11 (by omega), hs4ρ 11 (by omega) (by omega), hs3ρ 11 (by omega),
      hs1ρ 11 (by omega) (by omega) (by omega), i11, hs5ρ 8 (by omega), h4_8, hs5ρ 9 (by omega),
      hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega), hs1ρ 9 (by omega) (by omega) (by omega), i9,
      hs5ρ 18 (by omega), h4_18, hse, mul_one]
    rw [m2_vl_val μ0 bw (bw+count*F) n F st ct nG T2 (by omega) cfg.ds cfg.dc]
    simp only [hp, m2P, decide_eq_true_eq, mul_one]
    have hT2l : T2.lam = (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 n).1 := by simp only [hT2, hT1, hT, hse, mul_one]
    rw [hT2l]
  have e25' : s6.ρ 25 ≤ 1 := by
    rw [e25]
    exact (Nat.mul_le_mul (show (1 - (h2q3m2PosIt S.lam (n*g)).2) ≤ 1 by omega) hg01).trans (le_of_eq rfl)
  have e26' : s6.ρ 26 ≤ 1 := by
    rw [e26]
    exact (Nat.mul_le_mul (show (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) ≤ 1 by omega) gse).trans
      (le_of_eq rfl)
  have e27' : s6.ρ 27 ≤ 1 := by
    rw [h6_27]; unfold h2q3m2VlVal; split_ifs <;> omega
  have h6_17 : s6.ρ 17 = S.em := by
    rw [hs6ρ 17 (by omega), hs5ρ 17 (by omega), hs4ρ 17 (by omega) (by omega), hs3ρ 17 (by omega),
      hs1ρ 17 (by omega) (by omega) (by omega), i17]
  have h6_18 : s6.ρ 18 = S.se := by
    rw [hs6ρ 18 (by omega), hs5ρ 18 (by omega), h4_18]
  have hce : (1 - (h2q3m2PosIt S.lam (n*g)).2) * g ≤ S.em := by
    have : g ≤ S.em := by rw [hgd]; split_ifs with h <;> omega
    exact (Nat.mul_le_mul_right g (show (1 - (h2q3m2PosIt S.lam (n*g)).2) ≤ 1 by omega)).trans (by omega)
  have hos : (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) * S.se ≤ S.se :=
    (Nat.mul_le_mul_right _ (show (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) ≤ 1 by omega)).trans
      (by omega)
  have hUok := m2U_ok (m2E b) (lim := lim) (P := P) (d := d) (B := B) s6 S.em S.se _ _ _ h6_17 h6_18 e25 e26 rfl gem gse
    (by rw [e25] at e25'; exact e25') (by rw [e26] at e26'; exact e26') e27' hce hos (by omega)
  have hmain : smOk (m2E b) lim P d B (h2q3m2MnBody b) s := by
    rw [hbody, smOk_append]; refine ⟨okA, ?_⟩
    rw [smOk_append]; refine ⟨hZWok, ?_⟩
    rw [smOk_append]; refine ⟨hPok1, ?_⟩
    rw [smOk_append]; refine ⟨hCok1, ?_⟩
    rw [smOk_append]; refine ⟨hVok, ?_⟩
    exact hUok.1
  have hcZ : smCost (m2E b) (h2q3m2MnZ b) s1 ≤ 13*(F*g)+10 := by
    simp [smCost, h2q3m2MnZ, Sm.cost, Expr.cost, slEv, m2E, a22, a23]
    omega
  have hcW : smCost (m2E b) (h2q3m2MnW b) (smRun (m2E b) (h2q3m2MnZ b) s1) ≤ 70*(n*g)+68 := by
    rw [m2Z_run]
    simp [smCost, h2q3m2MnW, Sm.cost, Expr.cost, slEv, m2E, Function.update_apply, hs1ρ 8 (by omega) (by omega) (by omega), i8, a21]
    omega
  have hcP : smCost (m2E b) (h2q3m2MnP b) s3 ≤ 90*(n*g)+80 := by
    simp [smCost, h2q3m2MnP, Sm.cost, Expr.cost, slEv, m2E, Sm.step, h3_8, h3_21, Function.update_apply]
    omega
  have hcC : smCost (m2E b) (h2q3m2MnC b) s4 ≤ 90*(n*S.se)+80 := by
    simp [smCost, h2q3m2MnC, Sm.cost, Expr.cost, slEv, m2E, h4_8, h4_18]
    omega
  have hcV : smCost (m2E b) (h2q3m2MnV b) s5 ≤ nG*S.se*(50*n+140)+80 := by
    simp [smCost, h2q3m2MnV, Sm.cost, Expr.cost, slEv, m2E, Sm.step, h4_8, hs5ρ 8 (by omega), hs5ρ 9 (by omega),
      hs4ρ 9 (by omega) (by omega), hs3ρ 9 (by omega), hs1ρ 9 (by omega) (by omega) (by omega), i9,
      hs5ρ 18 (by omega), h4_18, Function.update_apply]
    omega
  have hcU : smCost (m2E b) h2q3m2MnU s6 ≤ 90 := hUok.2
  have hcost : smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 := by
    rw [hbody, smCost_append' _ h2q3m2MnA, smCost_append' _ (h2q3m2MnZ b ++ h2q3m2MnW b), smCost_append' _ (h2q3m2MnP b),
      smCost_append' _ (h2q3m2MnC b), smCost_append' _ (h2q3m2MnV b), smCost_append' _ (h2q3m2MnZ b)]
    have hF1 : F*g ≤ n := (Nat.mul_le_mul_left F hg01).trans (by have := cfg.Fn; omega)
    have h1 : n*g ≤ n := hng
    have h2 : n*S.se ≤ n := hnse
    have h3 : nG*S.se*(50*n+140) ≤ (n+1)*(50*n+140) :=
      Nat.mul_le_mul_right _ ((Nat.mul_le_mul cfg.nGn gse).trans (by omega))
    have h4 : 0 ≤ n^2 := Nat.zero_le _
    linarith [costA, hcZ, hcW, hcP, hcC, hcV, hcU]
  refine ⟨hmain, hcost, ?_⟩
  have hrun : smRun (m2E b) (h2q3m2MnBody b) s = smRun (m2E b) h2q3m2MnU s6 := by
    rw [hbody, smRun_append, smRun_append, smRun_append, smRun_append, smRun_append]
  rw [hrun]
  obtain ⟨u17, u18, uoth, uμ, ur⟩ := m2U_run (m2E b) s6 S.em S.se _ _ _ h6_17 h6_18 e25 e26 rfl
  have hall : ∀ x, x ≤ 16 → s6.ρ x = s.ρ x := by
    intro x hx
    rw [hs6ρ x (by omega), hs5ρ x (by omega), hs4ρ x (by omega) (by omega), hs3ρ x (by omega),
      hs1ρ x (by omega) (by omega) (by omega)]
  have hem : (tk p S).em = S.em - g*(1 - (h2q3m2PosIt S.lam (n*g)).2) + S.se*(1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) := rfl
  have hse' : (tk p S).se = S.se - S.se*(S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) -
      S.se*(1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) + g*(1 - (h2q3m2PosIt S.lam (n*g)).2) := rfl
  have hridx : (tk p S).ridx = S.ridx + g := rfl
  have hv_se : S.se * (1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) * s6.ρ 27 =
      S.se * (1 - S.se*(1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2)) *
      (if p.V (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).1 = true then 1 else 0) := by
    rcases (by omega : S.se = 0 ∨ S.se = 1) with h | h
    · simp [h]
    · rw [e27 h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uoth 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 2 (by omega), i2]
  · rw [uoth 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 7 (by omega), i7]
  · rw [uoth 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 8 (by omega), i8]
  · rw [uoth 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 9 (by omega), i9]
  · rw [uoth 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 10 (by omega), i10]
  · rw [uoth 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 11 (by omega), i11]
  · rw [uoth 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 12 (by omega), i12]
  · rw [uoth 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 14 (by omega), i14]
  · rw [uoth 15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hall 15 (by omega), i15]
  · rw [u17, hem, Nat.mul_comm (1 - _) g, Nat.mul_comm (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) S.se, hv_se]
  · rw [u18, hse', Nat.mul_comm (1 - _) g, Nat.mul_comm (1 - (h2q3m2CsIt (h2q3m2PosIt S.lam (n*g)).1 (n*S.se)).2) S.se, hv_se]
  · rw [uoth 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs6ρ 19 (by omega),
      hs5ρ 19 (by omega), h4_19, hridx]
  · rw [uμ, hs6μ, hs5μ]; rfl
  · rw [ur, hs6r, hs5, hCr, hs4, hPr]
    have hs3r2 : m3cells (bw+S.ridx*F) (F*g) ⊆ s3.r := by
      rw [hs3, smRun_append, m2Z_run, m2W_run]
      intro z hz; right; simpa [a22, a23, hs1ρ] using hz
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact hs3r (hr1 (Or.inl (Or.inl hz)))
    · exact hs3r (hr1 (Or.inl (Or.inr hz)))
    · have h1 : (tk p S).ridx * F = S.ridx*F + F*g := by rw [hridx]; ring
      rw [h1] at hz
      rcases m3cells_add bw (S.ridx*F) (F*g) hz with hz | hz
      · exact hs3r (hr1 (Or.inr hz))
      · exact hs3r2 hz

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2MainLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the main procedure runs `2*count` ticks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The initial letters: all ones on the `n` sites. -/
def m2Lam0 (n : ℕ) : ℕ → ℕ := fun k => if k < n then 1 else 0

theorem tkG_iter (p : TkP) (lam0 : ℕ → ℕ) (h4 : ∀ k, lam0 k ≤ 4) (hz : ∀ k, p.n ≤ k → lam0 k = 0) :
    ∀ j, TkG p ((tk p)^[j] (tkInit lam0))
  | 0 => by simpa using tkG_init p lam0 h4 hz
  | j+1 => by
    rw [Function.iterate_succ_apply']; exact tkG_step p _ (tkG_iter p lam0 h4 hz j)

theorem M2Inv_upd (μ0 : ℕ → ℤ) (r0 : Set ℤ) (bw count n nG st ct F pt : ℕ) (S : TkS) (s : SlSt) (v : ℕ) :
    M2Inv μ0 r0 bw count n nG st ct F pt S { s with ρ := Function.update s.ρ 20 v } ↔
      M2Inv μ0 r0 bw count n nG st ct F pt S s := by
  simp [M2Inv, Function.update_apply]

theorem m2Mn_dest (b : ℕ) : ∀ a ∈ h2q3m2MnBody b, a.dest ≠ some 20 := by
  simp [h2q3m2MnBody, h2q3m2MnA, h2q3m2MnZ, h2q3m2MnW, h2q3m2MnP, h2q3m2MnC, h2q3m2MnV, h2q3m2MnU,
    List.forall_mem_append, List.forall_mem_cons, Sm.dest]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem m2Mn_init (b : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ)
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT) :
    M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n) (tkInit (m2Lam0 n))
      (smRun (m2E b) (h2q3m2MnPre b) (m3init [r0a, τ, bw] μ0 r0)) := by
  obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e17, e18, e19, eoth, eμ, er⟩ :=
    m2Pre_regs b (m3init [r0a, τ, bw] μ0 r0) r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H
  refine ⟨?_, e7, e8, e9, e10, e11, e12, e14, e15, e17, e18, e19, ?_, ?_⟩
  · rw [eoth 2 (by omega)]; rfl
  · rw [eμ]
    funext z
    simp only [m2put, m2Mem, tkInit, m2Lam0, m3init]
    by_cases h : bw + count*F ≤ z ∧ z < bw+count*F+n
    · simp [h]; omega
    · simp [h]
  · rw [er]
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl hz
    · exact Or.inr hz
    · simp [m3cells] at hz; simp [tkInit] at hz; omega

set_option maxHeartbeats 800000 in
theorem h2q3m2Mn_imeets (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (r0a τ bw rd ra dsc geo count n nG st ct F pT : ℕ) (part : ℕ → ℕ)
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F (pT+τ*n) part)
    (hr : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], ((a : ℕ) : ℤ) ∈ r0)
    (hsp : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], a < lim.space)
    (hnn : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], 0 ≤ μ0 a)
    (hvB : max (max rd ra) (max (max dsc geo) (max (max count n) (max (max nG st) (max (max ct F) pT)))) ≤ B)
    (hrB : r0a+1 ≤ B ∧ rd+3 ≤ B ∧ dsc+3 ≤ B ∧ geo+4 ≤ B ∧ ra+5 ≤ B ∧ pT+τ*n ≤ B ∧ bw+count*F ≤ B)
    (hcB : 2*count+1 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P b d [(r0a : ℤ), (τ : ℤ), (bw : ℤ)] μ0 r0 (30*n+200 + (2*count*(700*(n+1)^2+30)+30))
      fun _ μ' r' => ∃ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[2*count] (tkInit (m2Lam0 n))) s ∧ μ' = s.μ ∧ s.r ⊆ r' := by
  have hnB : n ≤ B := by have := cfg.hw; have : n < 5^n := Nat.lt_pow_self (by norm_num); omega
  have hl4 : ∀ k, m2Lam0 n k ≤ 4 := fun k => by unfold m2Lam0; split_ifs <;> omega
  have hlz : ∀ k, (m2P μ0 st ct n nG F count part).n ≤ k → m2Lam0 n k = 0 := fun k hk => by
    unfold m2Lam0; rw [if_neg (by simp [m2P] at hk; omega)]
  have hstep : ∀ j < 2*count, ∀ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s →
      smOk (m2E b) lim P d B (h2q3m2MnBody b) s ∧ smCost (m2E b) (h2q3m2MnBody b) s ≤ 700*(n+1)^2 ∧
      M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j+1] (tkInit (m2Lam0 n)))
        { smRun (m2E b) (h2q3m2MnBody b) s with ρ := Function.update (smRun (m2E b) (h2q3m2MnBody b) s).ρ 20 (j+1) } := by
    intro j hj s hs
    obtain ⟨ok, c, inv⟩ := m2_tick (lim := lim) (P := P) (d := d) (B := B) b hPs hCs hCt hVl hZ hRw hB hd μ0 r0 bw count n nG st ct F
      (pT+τ*n) part cfg (by omega) _ (tkG_iter _ _ hl4 hlz j) s hs
    refine ⟨ok, c, ?_⟩
    rw [M2Inv_upd, Function.iterate_succ_apply']; exact inv
  have hhi : ∀ j ≤ 2*count, ∀ s, M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s →
      slRok s.ρ B (k 2 *' v 7) ∧ slEv s.ρ (k 2 *' v 7) = 2*count := by
    intro j hj s hs
    have i7 := hs.2.1
    simp [slRok, slEv, i7]; omega
  have hn2 : ((2*count : ℕ) : ℤ) ≤ lim.word := by
    have : ((2*count : ℕ) : ℤ) ≤ B := by exact_mod_cast (by omega)
    linarith
  have hI := h2q3m2_proc_imeets (d := d) (B := B) (P := P) (lim := lim) (m2E b) (p := b) hB (h2q3m2MnPre b) []
    (h2q3m2MnBody b) 20 (k 2 *' v 7) (2*count) [r0a, τ, bw] μ0 r0 hMn
    (fun j s => M2Inv μ0 r0 bw count n nG st ct F (pT+τ*n)
        ((tk (m2P μ0 st ct n nG F count part)) ^[j] (tkInit (m2Lam0 n))) s)
    (30*n+200) (700*(n+1)^2) 0
    (m2Pre_ok b hFl hB (by omega) _ r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H hr hsp hnn hvB hrB
      cfg.space cfg.spB cfg.B5 hn)
    (m2Pre_cost b _ r0a τ bw rd ra dsc geo count n nG st ct F pT rfl rfl rfl H)
    (by rw [M2Inv_upd]; simpa using m2Mn_init b μ0 r0 r0a τ bw rd ra dsc geo count n nG st ct F pT H)
    (m2Mn_dest b) hstep hhi (fun s _ => ⟨by simp [smOk], by simp [smCost]⟩) hn2
  refine hI.mono ?_ ?_
  · simp [Expr.cost]; nlinarith [Nat.zero_le count]
  · rintro ret μ' r' ⟨s, hs, _, h2, h3⟩
    exact ⟨_, hs, h2, h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Seq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the odometer sequence of the ranked bases and the final rows
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

section

variable {I G : Type*} [Fintype I] [LinearOrder I] {n : ℕ} (sites : G → Finset I) (cap : G → ℕ)
  [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]

/-- The number of capped bases. -/
abbrev m2Cnt : ℕ := ∑ code : Fin (2^(Fintype.card I)), alignedMaskBlockSize sites cap code

/-- The letter array of the base of rank `r`. -/
def m2Seq (e : I ≃ Fin n) (r : ℕ) : ℕ → ℕ :=
  if h : r < m2Cnt sites cap then
    h2q3m2LamOf e ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm ⟨r, h⟩).val
  else m2Lam0 n

theorem m2Seq_rank (e : I ≃ Fin n) (β : {base // AlignedBaseWithinCaps sites cap base}) :
    m2Seq sites cap e (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val =
      h2q3m2LamOf e β.val := by
  unfold m2Seq
  rw [dif_pos (Fin.is_lt _)]
  simp

theorem m2Seq_bounds (e : I ≃ Fin n) (r : ℕ) : ∀ k, m2Seq sites cap e r k ≤ 4 := by
  intro k
  unfold m2Seq
  split_ifs
  · exact (h2q3m2_arr_base e _).1 k
  · unfold m2Lam0; split_ifs <;> omega

theorem m2Seq_next (e : I ≃ Fin n) (he : StrictMono e) (hn : Fintype.card I = n)
    (V : (ℕ → ℕ) → Bool) (hV : ∀ lam, V lam = decide (h2q3m2Val e sites cap lam)) (r : ℕ)
    (hr : r + 1 < m2Cnt sites cap) :
    (if (h2q3m2PosInc (m2Seq sites cap e r) 0 n).2 then
        h2q3m2Search n V (2^n) (h2q3m2PosInc (m2Seq sites cap e r) 0 n).1
      else ((h2q3m2PosInc (m2Seq sites cap e r) 0 n).1, true)) = (m2Seq sites cap e (r+1), true) := by
  have hr0 : r < m2Cnt sites cap := by omega
  set rk := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl with hrk
  set β := rk.symm ⟨r, hr0⟩ with hβ
  have hrb : (rk β).val = r := by simp [hβ]
  obtain ⟨β', h1, h2⟩ := h2q3m2_next_spec sites cap e he hn β (by rw [hrb]; exact hr)
  have hs : m2Seq sites cap e r = h2q3m2LamOf e β.val := by
    rw [← hrb]; exact m2Seq_rank sites cap e β
  have hs' : m2Seq sites cap e (r+1) = h2q3m2LamOf e β'.val := by
    rw [← m2Seq_rank sites cap e β', h2, hrb]
  have hVf : V = fun l => decide (h2q3m2Val e sites cap l) := funext hV
  rw [hs, hs', hVf]
  unfold h2q3m2Next at h1
  exact h1

theorem m2Seq_zero (e : I ≃ Fin n) (he : StrictMono e) : m2Seq sites cap e 0 = m2Lam0 n := by
  obtain ⟨β, h1, h2⟩ := h2q3m2_init sites cap e he
  have := m2Seq_rank sites cap e β
  rw [h2] at this
  rw [this, h1]; rfl

theorem m2Cnt_pos (e : I ≃ Fin n) (he : StrictMono e) : 1 ≤ m2Cnt sites cap := by
  obtain ⟨β, h1, h2⟩ := h2q3m2_init sites cap e he
  have := (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).isLt
  unfold m2Cnt; omega

theorem m2Cnt_ge (hn : Fintype.card I = n) : 2^n ≤ m2Cnt sites cap := by
  rw [← hn]; exact alignedMaskScan_le_blocks sites cap

theorem m2Cnt_le : m2Cnt sites cap ≤ 5^(Fintype.card I) := by
  have h := Fintype.card_congr (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl)
  simp only [Fintype.card_fin] at h
  have h2 : Fintype.card {base // AlignedBaseWithinCaps sites cap base} ≤
      Fintype.card (I → Option (Bool × Bool)) := Fintype.card_subtype_le _
  simp at h2
  unfold m2Cnt; rw [← h]; simpa using h2

end

section

variable (p : TkP)

theorem tk_ridx_stable (hc : p.count ≤ s.ridx) : (tk p s).ridx = s.ridx := by
  have : p.g s = 0 := by simp [TkP.g]; omega
  simp [tk, this]

theorem tk_iter_ridx (t : ℕ) : ∀ s : TkS, p.count ≤ s.ridx → ((tk p)^[t] s).ridx = s.ridx := by
  induction t with
  | zero => intro s _; rfl
  | succ t ih =>
    intro s h
    rw [Function.iterate_succ_apply, ih _ (by rw [tk_ridx_stable p h]; exact h), tk_ridx_stable p h]

theorem tk_final_ridx (seq : ℕ → ℕ → ℕ)
    (h4 : ∀ r < p.count, ∀ k, seq r k ≤ 4)
    (hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (seq r) 0 p.n).2 then h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (seq r) 0 p.n).1
        else ((h2q3m2PosInc (seq r) 0 p.n).1, true)) = (seq (r+1), true))
    (hc0 : h2q3m2Code (seq 0) 0 p.n = 0) (hc : 1 ≤ p.count) (T : ℕ) (hT : 2*p.count ≤ T)
    (h2n : 2^p.n ≤ p.count) :
    ((tk p)^[T] (tkInit (seq 0))).ridx = p.count := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := tk_sim p seq h4 hnext hc0 hc (p.count-1) (by omega)
  set s := (tk p)^[(p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n] (tkInit (seq 0)) with hs
  have hcl := h2q3m2_code_lt (seq (p.count-1)) p.n 0
  have te := tk_emit p s i2 i3 (by omega)
  rw [i1] at te
  have hT' : (p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1 ≤ T := by omega
  obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le hT'
  have e : T = t' + ((p.count-1) + h2q3m2Code (seq (p.count-1)) 0 p.n + 1) := by omega
  rw [e, Function.iterate_add_apply, Function.iterate_succ_apply', ← hs]
  have hr1 : (tk p s).ridx = p.count := by rw [te]; simp only [i4]; omega
  rw [tk_iter_ridx p t' _ (by omega), hr1]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Vbr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the machine's validity test is the abstract one
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

theorem m2_cnt_eq {I : Type*} [Fintype I] {n : ℕ} (e : I ≃ Fin n) (S : Finset I) (lam : ℕ → ℕ)
    (sv : ℕ → ℕ) (hsv : ∀ x, sv (e x).val = if x ∈ S then 1 else 0) :
    h2q3m2Cnt lam sv n = (S.filter (fun x => lam (e x).val = 0)).card := by
  unfold h2q3m2Cnt
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun k => if lam k = 0 then sv k else 0) n,
    ← Equiv.sum_comp e (fun k => if lam k = 0 then sv k else 0), ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ S), (if lam (e x).val = 0 then sv (e x).val else 0) =
      ∑ x ∈ S, (if lam (e x).val = 0 then 1 else 0) := by
    have : Finset.univ.filter (· ∈ S) = S := by ext x; simp
    rw [this]
    exact Finset.sum_congr rfl fun x hx => by rw [hsv x, if_pos hx]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ S), (if lam (e x).val = 0 then sv (e x).val else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hx' : x ∉ S := (Finset.mem_filter.mp hx).2
      rw [hsv x, if_neg hx']; simp
  rw [h1, h2, add_zero]

theorem m2_V_bridge {I G : Type*} [Fintype I] [LinearOrder I] {n nG : ℕ} (e : I ≃ Fin n)
    (sites : G → Finset I) (cap : G → ℕ) (eG : G ≃ Fin nG) (μ : ℕ → ℤ) (st ct : ℕ)
    (hs : ∀ g i, μ (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ (ct + (eG g).val) = (cap g : ℤ)) (lam : ℕ → ℕ) :
    (∀ g' < nG, h2q3m2Cnt lam (h2q3m2SvRow μ st n g') n ≤ h2q3m2CapM μ ct g') ↔
      h2q3m2Val e sites cap lam := by
  constructor
  · intro h g
    have := h (eG g).val (eG g).isLt
    rw [m2_cnt_eq e (sites g) lam _ (fun x => by
      simp only [h2q3m2SvRow]; rw [hs g x]; split_ifs <;> simp)] at this
    simpa [h2q3m2CapM, hc g] using this
  · intro h g' hg'
    obtain ⟨g, hg⟩ := eG.surjective ⟨g', hg'⟩
    have hg2 : (eG g).val = g' := by rw [hg]
    rw [← hg2]
    have := h g
    rw [← m2_cnt_eq e (sites g) lam (h2q3m2SvRow μ st n (eG g).val) (fun x => by
      simp only [h2q3m2SvRow]; rw [hs g x]; split_ifs <;> simp)] at this
    simpa [h2q3m2CapM, hc g] using this

theorem m2_V_decide {I G : Type*} [Fintype I] [LinearOrder I] {n nG : ℕ} (e : I ≃ Fin n)
    (sites : G → Finset I) (cap : G → ℕ) (eG : G ≃ Fin nG) (μ : ℕ → ℤ) (st ct : ℕ)
    (hs : ∀ g i, μ (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ (ct + (eG g).val) = (cap g : ℤ)) (lam : ℕ → ℕ) :
    decide (∀ g' < nG, h2q3m2Cnt lam (h2q3m2SvRow μ st n g') n ≤ h2q3m2CapM μ ct g') =
      decide (h2q3m2Val e sites cap lam) :=
  decide_eq_decide.2 (m2_V_bridge e sites cap eG μ st ct hs hc lam)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Horner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the accumulation scan is the base-5 Horner sum of a unit's letters
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The Horner fold of a list of indices. -/
def m2Horner (lam : ℕ → ℕ) (l : List ℕ) : ℕ := l.foldr (fun i acc => lam i + 5*acc) 0

theorem m2RwIt_horner (part lam : ℕ → ℕ) (n f : ℕ) : ∀ j, j ≤ n →
    h2q3m2RwIt part lam n j f = m2Horner lam ((List.range' (n-j) j).filter (fun i => part i = f))
  | 0, _ => by simp [h2q3m2RwIt, m2Horner]
  | j+1, hj => by
    have ih := m2RwIt_horner part lam n f j (by omega)
    have hr : List.range' (n-(j+1)) (j+1) = (n-1-j) :: List.range' (n-j) j := by
      rw [List.range'_succ, show n-(j+1)+1 = n-j by omega, show n-1-j = n-(j+1) by omega]
    simp only [h2q3m2RwIt, Function.update_apply, hr, List.filter_cons]
    by_cases h : f = part (n-1-j)
    · subst h
      simp only [ite_true, decide_true, m2Horner, List.foldr_cons]
      have ih' : h2q3m2RwIt part lam n j (part (n-1-j)) = m2Horner lam (List.filter (fun i => decide (part i = part (n-1-j))) (List.range' (n-j) j)) := ih
      rw [ih']; unfold m2Horner; omega
    · have h' : ¬ part (n-1-j) = f := fun e => h e.symm
      simp only [h, ite_false, h', decide_false, Bool.false_eq_true]
      rw [ih]

theorem m2Horner_eq (lam : ℕ → ℕ) : ∀ (l : List ℕ),
    m2Horner lam l = ∑ j : Fin l.length, lam (l[j.val]) * 5^j.val
  | [] => by simp [m2Horner]
  | a :: l => by
    show m2Horner lam (a :: l) = ∑ j : Fin (l.length+1), _
    rw [Fin.sum_univ_succ]
    have ih := m2Horner_eq lam l
    simp only [m2Horner, List.foldr_cons] at ih ⊢
    rw [ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

theorem m2Horner_code (lam : ℕ → ℕ) (l : List ℕ) (nf : ℕ) (hl : l.length = nf) (c : Fin nf → ℕ)
    (hc : ∀ j : Fin nf, ∃ i, l[j.val]? = some i ∧ c j = lam i) :
    m2Horner lam l = ∑ j : Fin nf, c j * 5^j.val := by
  subst hl
  rw [m2Horner_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i, hi, hcj⟩ := hc j
  rw [hcj]
  have : l[j.val] = i := by simpa [List.getElem?_eq_getElem j.isLt] using hi
  rw [this]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Core` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the core assembly in abstract form

The main procedure writes `RwIt part (seq r) n n f` at `bw + r*F + f` for the base of rank `r`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

open Classical

noncomputable section

theorem m2_cost_le (n count : ℕ) :
    30*n+200 + (2*count*(700*(n+1)^2+30)+30) ≤ 2000*((count+1)*(n+1)^2) := by
  have h1 : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : n ≤ (n+1)^2 := by nlinarith
  have h3 : count ≤ count*(n+1)^2 := by nlinarith
  nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxHeartbeats 800000 in
theorem m2_core {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I => ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    {n nG : ℕ} (e : I ≃ Fin n) (he : StrictMono e) (hcard : Fintype.card I = n) (eG : G ≃ Fin nG)
    (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (r0a τ bw rd ra dsc geo count st ct F pT : ℕ) (part : ℕ → ℕ)
    (hcnt : count = m2Cnt sites cap)
    (hs : ∀ g i, μ0 (st + (eG g).val*n + (e i).val) = if i ∈ sites g then 1 else 0)
    (hc : ∀ g, μ0 (ct + (eG g).val) = (cap g : ℤ))
    (H : M2Hdr μ0 r0a rd ra dsc geo count n nG st ct F pT)
    (cfg : M2Cfg lim B μ0 r0 bw count n nG st ct F (pT+τ*n) part)
    (hr : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], ((a : ℕ) : ℤ) ∈ r0)
    (hsp : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], a < lim.space)
    (hnn : ∀ a ∈ [r0a+1, rd+1, rd+2, rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4], 0 ≤ μ0 a)
    (hvB : max (max rd ra) (max (max dsc geo) (max (max count n) (max (max nG st) (max (max ct F) pT)))) ≤ B)
    (hrB : r0a+1 ≤ B ∧ rd+3 ≤ B ∧ dsc+3 ≤ B ∧ geo+4 ≤ B ∧ ra+5 ≤ B ∧ pT+τ*n ≤ B ∧ bw+count*F ≤ B)
    (hcB : 2*count+1 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P b d [(r0a : ℤ), (τ : ℤ), (bw : ℤ)] μ0 r0 (2000*((count+1)*(n+1)^2))
      fun _ μ' r' => SameOutside μ0 μ' bw (count*F+n) ∧ r0 ⊆ r' ∧
        H2Q3SIn r' 0 (bw+count*F) bw (count*F) ∧
        ∀ r < count, ∀ f < F, μ' (bw+r*F+f) = (h2q3m2RwIt part (m2Seq sites cap e r) n n f : ℤ) := by
  have hI := h2q3m2Mn_imeets (lim := lim) (P := P) (d := d) (B := B) b hMn hPs hCs hCt hVl hZ hRw hFl hB hd μ0 r0
    r0a τ bw rd ra dsc geo count n nG st ct F pT part H cfg hr hsp hnn hvB hrB hcB hn
  refine hI.mono (m2_cost_le n count) ?_
  rintro ret μ' r' ⟨s, hinv, rfl, hsr⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmem, hsub⟩ := hinv
  set p := m2P μ0 st ct n nG F count part with hp
  set S := (tk p)^[2*count] (tkInit (m2Lam0 n)) with hS
  have hV : ∀ lam, p.V lam = decide (h2q3m2Val e sites cap lam) := fun lam =>
    m2_V_decide e sites cap eG μ0 st ct hs hc lam
  have hc1 : 1 ≤ p.count := by simp only [hp, m2P]; exact cfg.count1
  have h0 : m2Seq sites cap e 0 = m2Lam0 n := m2Seq_zero sites cap e he
  have hpc : p.count = m2Cnt sites cap := by simp [hp, m2P, hcnt]
  have h4 : ∀ r < p.count, ∀ k, m2Seq sites cap e r k ≤ 4 := fun r _ k => m2Seq_bounds sites cap e r k
  have hnext : ∀ r, r+1 < p.count →
      (if (h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).2 then
        h2q3m2Search p.n p.V (2^p.n) (h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).1
        else ((h2q3m2PosInc (m2Seq sites cap e r) 0 p.n).1, true)) = (m2Seq sites cap e (r+1), true) := by
    intro r hr'
    rw [hpc] at hr'
    have := m2Seq_next sites cap e he hcard p.V hV r hr'
    simpa [hp, m2P] using this
  have hc0 : h2q3m2Code (m2Seq sites cap e 0) 0 p.n = 0 := by
    rw [h0]
    rw [h2q3m2_code_sum_range]
    exact Finset.sum_eq_zero fun t ht => by
      have h' : t < n := Finset.mem_range.mp ht
      simp [m2Lam0, h']
  have h2n : 2^p.n ≤ p.count := by
    rw [hpc]; simp only [hp, m2P]; rw [← hcard]; exact m2Cnt_ge sites cap rfl
  have hrows := tk_final p (m2Seq sites cap e) h4 hnext hc0 hc1 h2n (2*count) (by simp [hp, m2P])
  have hridx := tk_final_ridx p (m2Seq sites cap e) h4 hnext hc0 hc1 (2*count) (by simp [hp, m2P]) h2n
  rw [h0] at hrows hridx
  have hrc : S.ridx = count := by rw [hS]; simpa [hp, m2P] using hridx
  rw [hmem]
  refine ⟨?_, fun z hz => hsr (hsub (Or.inl (Or.inl hz))), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · intro y hy
    simp only [m2Mem]
    rw [if_neg, if_neg]
    · intro h
      have : S.ridx ≤ count := hrc.le
      have := Nat.mul_le_mul_right F this
      rcases hy with hy | hy <;> omega
    · rcases hy with hy | hy <;> omega
  · intro i hi0 hi
    apply hsr
    apply hsub
    right
    simp only [m3cells, Set.mem_ofPred_eq, hrc]
    omega
  · intro r hr' f hf
    simp only [m2Mem]
    have hlt : bw+r*F+f < bw+count*F := by nlinarith
    rw [if_neg (by omega), if_pos ⟨by omega, by rw [hrc]; omega⟩]
    have := hrows r hr' f hf
    have e1 : bw+r*F+f-bw = r*F+f := by omega
    rw [e1]
    simp only [hp, m2P] at this
    rw [hS]; exact_mod_cast this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): unpacking the dictionary descriptor and the geometry tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m2_dense_mem {live : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan live a l) {i : ℕ} (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by omega) (by exact_mod_cast hi)
  simpa using this

theorem m2_cells_sub {live : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan live a l) :
    m3cells a l ⊆ live := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  have := h (z - a) (by omega) (by omega)
  simpa using this

theorem m2_cells_sub' {live : Set ℤ} {a l a' l' : ℕ} (h : oracleLightDenseSpan live a l)
    (h1 : a ≤ a') (h2 : a'+l' ≤ a+l) : m3cells a' l' ⊆ live := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  have := h (z - a) (by omega) (by omega)
  simpa using this

theorem m2_dn_unpack {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ) (live : Set ℤ) (dsc fr : ℕ)
    (h : H2ADictNat D e mem live dsc fr) :
    ∃ (nG st ct : ℕ) (eG : D.SG ≃ Fin nG),
      mem dsc = (h2QSites x hp : ℕ) ∧ mem (dsc+1) = nG ∧ mem (dsc+2) = st ∧ mem (dsc+3) = ct ∧
      oracleLightDenseSpan live dsc 9 ∧ dsc+9 ≤ fr ∧
      (letI := D.ord; StrictMono e) ∧
      (letI := D.ord; ∀ g i, mem (st+(eG g).val*h2QSites x hp+(e i).val) = if i ∈ D.sites g then 1 else 0) ∧
      (∀ g, mem (ct+(eG g).val) = (D.cap g : ℤ)) ∧
      st+nG*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live st (nG*h2QSites x hp) ∧
      ct+nG ≤ fr ∧ oracleLightDenseSpan live ct nG ∧ nG ≤ h2QSites x hp+1 := by
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hseg, hd9, hf9, hmono, -, hsite, hcap,
    -, -, -, hst, hsd, hct, hcd, -, -, -, -, -, -, -, -, hnG, -⟩ := h
  refine ⟨nG, siteTab, capTab, eG, ?_, ?_, ?_, ?_, hd9, hf9, hmono, hsite, hcap, hst, hsd, hct, hcd, hnG⟩
  · simpa using hseg 0 (by simp)
  · simpa using hseg 1 (by simp)
  · simpa using hseg 2 (by simp)
  · simpa using hseg 3 (by simp)

theorem m2_gm_unpack {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (live : Set ℤ) (geo fr : ℕ) (h : H2MGeomAt G e mem live geo fr) :
    ∃ pT : ℕ, mem geo = F ∧ mem (geo+4) = pT ∧ oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ fr ∧
      (∀ (τ : Fin T) (i : Fin (h2QSites x hp)), ∃ f : Fin F,
        mem (pT+τ.val*h2QSites x hp+i.val) = (f.val : ℤ)) ∧
      pT+T*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live pT (T*h2QSites x hp) ∧
      (∀ (τ : Fin T) (f : Fin F),
      (h2MUnitSites (h2QSites x hp) (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val).length =
        ((G.fam τ).U f).n ∧
      ∀ j : Fin ((G.fam τ).U f).n, ∃ i : Fin (h2QSites x hp),
        (h2MUnitSites (h2QSites x hp) (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val)[j.val]? =
          some i.val ∧
        (∀ w, G.qword τ w f j = w (e.symm i)) ∧ ∀ β, G.bw τ β f j = β.val (e.symm i)) := by
  obtain ⟨L, nmax, partTab, pickTab, unitTab, hseg, hd7, hf7, -, hpart, hunit, -, -, hpt, hptd, -⟩ := h
  refine ⟨partTab, ?_, ?_, hd7, hf7, hpart, hpt, hptd, hunit⟩
  · simpa using hseg 0 (by simp)
  · simpa using hseg 4 (by simp)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Asm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): decoding the record, and the spec of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

open Classical

noncomputable section

theorem m2_unit_list (n f : ℕ) (row : ℕ → ℤ) (part : ℕ → ℕ) (hpart : ∀ k < n, row k = (part k : ℤ)) :
    (List.range' 0 n).filter (fun i => decide (part i = f)) = h2MUnitSites n row f := by
  unfold h2MUnitSites
  rw [← List.range_eq_range']
  refine List.filter_congr fun i hi => ?_
  have := hpart i (List.mem_range.mp hi)
  simp [this]

/-- The word code of a base is the Horner sum the machine computes. -/
theorem m2_code_eq (n nf f : ℕ) (row : ℕ → ℤ) (part : ℕ → ℕ) (hpart : ∀ k < n, row k = (part k : ℤ))
    (lam : ℕ → ℕ) (c : Fin nf → ℕ) (hl : (h2MUnitSites n row f).length = nf)
    (hc : ∀ j : Fin nf, ∃ i, (h2MUnitSites n row f)[j.val]? = some i ∧ c j = lam i) :
    h2q3m2RwIt part lam n n f = ∑ j : Fin nf, c j * 5^j.val := by
  rw [m2RwIt_horner part lam n f n le_rfl, Nat.sub_self, m2_unit_list n f row part hpart]
  exact m2Horner_code lam _ nf hl c hc

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Spec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the specification of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

open Classical

noncomputable section

set_option maxHeartbeats 1600000 in
theorem m2_bases_meets (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (P : Program) (b : ℕ) (hMn : P[b]? = some (h2q3m2Mn b))
    (hPs : P[b+1]? = some h2q3m2Ps) (hCs : P[b+2]? = some h2q3m2Cs) (hCt : P[b+3]? = some h2q3m2Ct)
    (hVl : P[b+4]? = some (h2q3m2Vl (b+3))) (hZ : P[b+5]? = some h2q3m3Zero) (hRw : P[b+6]? = some h2q3m2Rw)
    (hFl : P[b+7]? = some h2q3m2Fl) (A : H2Q3MAddr) (hA : A.bases = b) :
    H2Q3MBasesSpec C Q Nb M ε ps 2000 A P := by
  intro lim d x _ hp o mem live τ bw henv std hd hfr hsp hw
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := henv
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, hgcap, -, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨nG, st, ct, eG, c6, c7, c8, c9, hd9, hf9, hmono, hs, hc, hst, hsd, hct, hcd, hnG⟩ :=
    m2_dn_unpack o.D e mem live dsc o.rd hDN
  obtain ⟨pT, c10, c11, hd7, hf7, hpart, hpt, hptd, hunit⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c3 : mem (o.rd+2) = (dsc : ℤ) := by simpa using hsegr 2 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5 : mem (ra+5) = (o.D.count : ℤ) := by simpa using hsegA 5 (by simp)
  subst hA
  letI := o.D.fin
  letI := o.D.ord
  have hcnt : o.D.count = m2Cnt o.D.sites o.D.cap := rfl
  have hcard : Fintype.card o.D.I = h2QSites x hp := by simpa using Fintype.card_congr e
  have hcnt1 : 1 ≤ o.D.count := by rw [hcnt]; exact m2Cnt_pos _ _ e hmono
  have hcle : o.D.count ≤ 5^(h2QSites x hp) := by
    rw [hcnt]; have := m2Cnt_le o.D.sites o.D.cap; rwa [hcard] at this
  have hF : o.F ≤ h2QSites x hp := hgcap.1
  have hcF : o.D.count ≤ o.D.count*o.F := Nat.le_mul_of_pos_right _ hF0
  have hτn : τ.val*h2QSites x hp + h2QSites x hp ≤ o.T*h2QSites x hp := by
    have := Nat.mul_le_mul_right (h2QSites x hp) (Nat.succ_le_of_lt τ.isLt)
    rw [Nat.succ_mul] at this; exact this
  have hBe : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg (by linarith [std.const_le])
  have h100 : (100:ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact std.const_le
  have h5 : 5^(h2QSites x hp+1) ≤ lim.word.toNat := by
    have : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact hw
    exact_mod_cast this
  have hspB : lim.space ≤ lim.word.toNat := by
    have : (lim.space : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [hBe]; exact std.space_le
    exact_mod_cast this
  have h5n : 5^(h2QSites x hp) ≤ lim.word.toNat :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) h5
  have h5pos : 1 ≤ 5^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
  have h5s : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
  have hpartP : ∀ k < h2QSites x hp, mem (pT+τ.val*h2QSites x hp+k) =
      (((mem (pT+τ.val*h2QSites x hp+k)).toNat : ℕ) : ℤ) ∧ (mem (pT+τ.val*h2QSites x hp+k)).toNat < o.F := by
    intro k hk
    obtain ⟨f, hf⟩ := hpart τ ⟨k, hk⟩
    simp only at hf
    rw [hf]
    simp
  have hsitesP : ∀ g < nG, ∀ k < h2QSites x hp, 0 ≤ mem (st+g*h2QSites x hp+k) ∧
      mem (st+g*h2QSites x hp+k) ≤ 1 := by
    intro g hg k hk
    have := hs (eG.symm ⟨g, hg⟩) (e.symm ⟨k, hk⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; split_ifs <;> simp
  have hcapsP : ∀ g < nG, 0 ≤ mem (ct+g) := by
    intro g hg
    have := hc (eG.symm ⟨g, hg⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; positivity
  have lp : m3cells (pT+τ.val*h2QSites x hp) (h2QSites x hp) ⊆ live :=
    m2_cells_sub' (a := pT) (l := o.T*h2QSites x hp) (by simpa only [Nat.cast_mul] using hptd) (by omega) (by omega)
  have ls : m3cells st (nG*h2QSites x hp) ⊆ live := m2_cells_sub (a := st) (l := nG*h2QSites x hp) (by simpa only [Nat.cast_mul] using hsd)
  have lc : m3cells ct nG ⊆ live := m2_cells_sub hcd
  have cfg : M2Cfg lim lim.word.toNat mem live bw o.D.count (h2QSites x hp) nG st ct o.F
      (pT+τ.val*h2QSites x hp) (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat) :=
    ⟨hsp.trans' (by omega), hspB, by omega, h5n, hF, hnG, hcnt1, hpartP, hsitesP, hcapsP, lp, ls, lc,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  have H : M2Hdr mem o.r₀ o.rd ra dsc geo o.D.count (h2QSites x hp) nG st ct o.F pT :=
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩
  have hr : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      ((a : ℕ) : ℤ) ∈ live := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m2_dense_mem (l := 11) hd11 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 2) (by norm_num)
    · exact m2_dense_mem (l := 4) hdr4 (i := 3) (by norm_num)
    · exact m2_dense_mem (l := 6) hdA (i := 5) (by norm_num)
    · simpa using m2_dense_mem (l := 9) hd9 (i := 0) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 1) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 2) (by norm_num)
    · exact m2_dense_mem (l := 9) hd9 (i := 3) (by norm_num)
    · simpa using m2_dense_mem (l := 7) hd7 (i := 0) (by norm_num)
    · exact m2_dense_mem (l := 7) hd7 (i := 4) (by norm_num)
  have hsp' : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      a < lim.space := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hnn : ∀ a ∈ [o.r₀+1, o.rd+1, o.rd+2, o.rd+3, ra+5, dsc, dsc+1, dsc+2, dsc+3, geo, geo+4],
      0 ≤ mem a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]; positivity)
  have hvB : max (max o.rd ra) (max (max dsc geo) (max (max o.D.count (h2QSites x hp))
      (max (max nG st) (max (max ct o.F) pT)))) ≤ lim.word.toNat := by omega
  have hrB : o.r₀+1 ≤ lim.word.toNat ∧ o.rd+3 ≤ lim.word.toNat ∧ dsc+3 ≤ lim.word.toNat ∧
      geo+4 ≤ lim.word.toNat ∧ ra+5 ≤ lim.word.toNat ∧ pT+τ.val*h2QSites x hp ≤ lim.word.toNat ∧
      bw+o.D.count*o.F ≤ lim.word.toNat := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hcB : 2*o.D.count+1 ≤ lim.word.toNat := by omega
  have hnw : ((h2QSites x hp : ℕ) : ℤ) ≤ lim.word := by
    have : (lim.space : ℤ) ≤ lim.word := std.space_le
    omega
  have hBle : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := hBe.le
  have hd' : d+1 < lim.depth := by omega
  have hcore := m2_core (lim := lim) (P := P) (d := d) (B := lim.word.toNat) o.D.sites o.D.cap e hmono hcard eG
    A.bases hMn hPs hCs hCt hVl hZ hRw hFl hBle hd' mem live o.r₀ τ.val bw o.rd ra dsc geo o.D.count st ct o.F pT
    (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat) hcnt hs hc H cfg hr hsp' hnn hvB hrB hcB hnw
  refine hcore.mono le_rfl ?_
  rintro ret μ' r' ⟨hso, hlr, hIn, hrows⟩
  refine ⟨hso, hlr, hIn, ?_⟩
  intro β f
  have hrk := hrows (o.D.rank β).val (o.D.rank β).isLt f.val f.isLt
  rw [hrk]
  have hq : m2Seq o.D.sites o.D.cap e (o.D.rank β).val = h2q3m2LamOf e β.val := m2Seq_rank _ _ e β
  rw [hq]
  obtain ⟨hlen, hj⟩ := hunit τ f
  have hc' : ∀ j : Fin ((o.G.fam τ).U f).n, ∃ i, (h2MUnitSites (h2QSites x hp)
      (fun i => mem (pT+τ.val*h2QSites x hp+i)) f.val)[j.val]? = some i ∧
      h2QLetter (o.G.bw τ β f j) = h2q3m2LamOf e β.val i := by
    intro j
    obtain ⟨i, hi, -, hb⟩ := hj j
    refine ⟨i.val, hi, ?_⟩
    rw [hb β]
    have := h2q3m2_lamOf_e e β.val (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  have key := m2_code_eq (h2QSites x hp) ((o.G.fam τ).U f).n f.val
    (fun i => mem (pT+τ.val*h2QSites x hp+i)) (fun k => (mem (pT+τ.val*h2QSites x hp+k)).toNat)
    (fun k hk => (hpartP k hk).1) (h2q3m2LamOf e β.val) (fun j => h2QLetter (o.G.bw τ β f j)) hlen hc'
  rw [key]
  unfold h2Q3WordCode
  rfl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM2Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the part and `h2Q3M_m2_bases_done`

STATUS UPDATE 5 (assembly DONE; `h2Q3M_m2_bases_done` in FrontierH2_Q3_MargM2Done.lean): files `Seq` (`m2Seq` = letter array of the
base of rank r from `h2q3m2_next_spec`/`_init`; `tk_final_ridx`), `Vbr` (machine validity = `h2q3m2Val`), `Horner`
(`RwIt` = base-5 Horner sum), `Core` (`m2_core`: abstract IMeets with rows `RwIt part (m2Seq r) n n f`, cost 2000*((count+1)*(n+1)^2)),
`Dec` (unpack `H2ADictNat`/`H2MGeomAt`), `Asm` (`m2_code_eq`), `Spec` (`m2_bases_meets`: decode env -> `M2Hdr`/`M2Cfg`,
B = lim.word.toNat, count <= 5^n gives 2*count+1 <= word), `Done` (`h2q3m2Part`, constant 2000).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The procedure with its callees at `b+1..b+7`; the constant is `2000`. -/
def h2q3m2Part (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2Q3MPart 1 (fun A _ => A.bases) (fun _ _ => True) (H2Q3MBasesSpec C Q Nb M ε ps 2000) where
  lib A := [h2q3m2Mn A.bases, h2q3m2Ps, h2q3m2Cs, h2q3m2Ct, h2q3m2Vl (A.bases+3), h2q3m3Zero,
    h2q3m2Rw, h2q3m2Fl]
  len := 8
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.bases = base := by simpa using hown 0
    subst hA
    exact m2_bases_meets C Q Nb M ε ps P A.bases (by simpa using hinst 0 (by simp))
      (by simpa using hinst 1 (by simp)) (by simpa using hinst 2 (by simp))
      (by simpa using hinst 3 (by simp)) (by simpa using hinst 4 (by simp))
      (by simpa using hinst 5 (by simp)) (by simpa using hinst 6 (by simp))
      (by simpa using hinst 7 (by simp)) A rfl

/-- (M2, M) -/
theorem h2Q3M_m2_bases_done : type_of% @h2Q3M_m2_bases := fun C Q Nb M ε ps =>
  ⟨2000, ⟨h2q3m2Part C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_m2_bases_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD0Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D0: the site body

Registers: `0 k, 1 W, 2 ob, 3 t, 4 jf, 5 mt, 6 st, 7 s, 8 j, 9 jx, 10 sp, 11 pw4, 12 om12, 13 yp,
14 omul`, temporaries `15 rin, 16 rout, 17 lo, 18 re, 19 cm, 20 sg, 21 wc, 22 ym`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Safety side condition on a frame. -/
macro "d0safe" : tactic =>
  `(tactic| (simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, -abs_mul] <;> push_cast <;> omega))

/-- Value side condition on a frame. -/
macro "d0val" : tactic => `(tactic| (simp [Expr.val, Op.eval, frame] <;> push_cast <;> omega))

/-- Reads side condition on a frame. -/
macro "d0reads" : tactic => `(tactic| simp [OracleNativeExpressionReads])

/-- One assignment on a frame. -/
macro "d0set " z:term : tactic =>
  `(tactic| (refine IEnds.setToThen $z ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost] <;> omega) ?_
    <;> simp only [setLocal]))

/-- Defaults, then the classification. -/
def wbD0Class : Stmt :=
  .set 15 (k 4 -' v 7) ;; .set 16 (k 4) ;; .set 17 (k 0) ;; .set 18 (k 4) ;; .set 19 (k 1) ;;
  .set 20 (k 0) ;; .set 21 (k 0) ;;
  .ite (v 7 =' v 2)
    (.ite (v 9 <' v 1)
      (.ite (M (v 4 +' v 9) =' k 1)
        (.set 15 (k 1) ;; .set 16 (k 1) ;; .set 17 (k 3 -' v 7) ;; .set 18 (k 2) ;;
          .set 19 (k 1 +' v 7) ;; .set 20 (k 1) ;; .set 21 (k 4) ;; .skip)
        (.set 15 (k 2) ;; .set 16 (k 2) ;; .set 18 (k 2) ;; .set 19 (k 1 +' v 7) ;; .set 21 (k 2) ;; .skip))
      .skip)
    .skip

/-- The register list. -/
def wbD0Fr (k W ob t jf mt st s j jx sp pw4 om12 yp omul : ℕ) (a b c d e f g h : ℤ) : List ℤ :=
  [(k : ℤ), W, ob, t, jf, mt, st, s, j, jx, sp, pw4, om12, yp, omul, a, b, c, d, e, f, g, h]

def wbD0CIn (wc s : ℕ) : ℕ := if wc = 0 then 4-s else if wc = 2 then 2 else 1
def wbD0COut (wc : ℕ) : ℕ := if wc = 0 then 4 else if wc = 2 then 2 else 1
def wbD0CLo (wc s : ℕ) : ℕ := if wc = 4 then 3-s else 0
def wbD0CRe (wc : ℕ) : ℕ := if wc = 0 then 4 else 2
def wbD0CCm (wc s : ℕ) : ℕ := if wc = 0 then 1 else 1+s
def wbD0CSg (wc : ℕ) : ℕ := if wc = 4 then 1 else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem wbD0_class_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul : ℕ}
    {a b c d' e f g h : ℤ} {Jb : Bool} (hs : s < 2) (hob : ob < 2)
    (hJ : jx < W → μ (jf+jx) = if Jb then 1 else 0) (hL : jx < W → ((jf+jx : ℕ) : ℤ) ∈ r)
    (hsp : jx < W → jf+jx < lim.space) (hw16 : (16 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Class ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul a b c d' e f g h), μ⟩ r 100
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h) := by
  unfold wbD0Class wbD0Fr
  have hc4 : ((4 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc3 : ((3 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc2 : ((2 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc1 : ((1 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc0 : ((0 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  d0set (((4 - s : ℕ)) : ℤ)
  d0set (4 : ℤ)
  d0set (0 : ℤ)
  d0set (4 : ℤ)
  d0set (1 : ℤ)
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have htn : ((jf : ℤ)+jx).toNat = jf+jx := by omega
  have hfin : ∀ σ' : State, ∀ l : List ℤ, σ'.loc = frame l → σ'.mem = μ →
      l = wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h →
      r = r → σ'.mem = μ ∧ σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h) := by
    intro σ' l h1 h2 h3 _; rw [← h3]; exact ⟨h2, h1⟩
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro h1
    simp only [Cond.Holds, Expr.val, frame] at h1
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    have h1' : s = ob := by exact_mod_cast h1
    subst h1'
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      simp only [Cond.Holds, Expr.val, frame] at h2
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : jx < W := by exact_mod_cast h2
      have hJm : μ (jf+jx) = if Jb then 1 else 0 := hJ h2'
      have hsp' := hsp h2'
      refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost])
      · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr, abs_le, -abs_mul]
        omega
      · simp [OracleNativeConditionReads, OracleNativeExpressionReads, Expr.val, frame]
        exact_mod_cast hL h2'
      · intro h3
        simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero, Op.eval] at h3
        have h3' : μ (jf+jx) = 1 := by rw [← htn]; exact h3
        have hJb : Jb = true := by rw [hJm] at h3'; cases Jb <;> simp_all
        d0set (1 : ℤ)
        d0set (1 : ℤ)
        d0set (((3 - s : ℕ)) : ℤ)
        d0set (2 : ℤ)
        d0set (((1 + s : ℕ)) : ℤ)
        d0set (1 : ℤ)
        d0set (4 : ℤ)
        refine IEnds.skip ⟨rfl, rfl, ?_⟩
        have hwc : wbD0Wc s s jx W Jb = 4 := by simp [wbD0Wc, h2', hJb]
        simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
        simp
      · intro h3
        simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero, Op.eval] at h3
        have h3' : μ (jf+jx) ≠ 1 := by rw [← htn]; exact h3
        have hJb : Jb = false := by rw [hJm] at h3'; cases Jb <;> simp_all
        d0set (2 : ℤ)
        d0set (2 : ℤ)
        d0set (2 : ℤ)
        d0set (((1 + s : ℕ)) : ℤ)
        d0set (2 : ℤ)
        refine IEnds.skip ⟨rfl, rfl, ?_⟩
        have hwc : wbD0Wc s s jx W Jb = 2 := by simp [wbD0Wc, h2', hJb]
        simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
        simp
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : ¬ jx < W := by exact_mod_cast h2
      refine IEnds.skip ⟨rfl, rfl, ?_⟩
      have hwc : wbD0Wc s s jx W Jb = 0 := by simp [wbD0Wc, h2']
      simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
      simp
  · intro h1
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h1
    have h1' : ¬ s = ob := by exact_mod_cast h1
    refine IEnds.skip ⟨rfl, rfl, ?_⟩
    have hwc : wbD0Wc s ob jx W Jb = 0 := by simp [wbD0Wc, h1']
    simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
    simp

/-- The first six stores of a site row. -/
def wbD0RestA : Stmt :=
  .store (v 10) (v 15) ;; .store (v 10 +' k 1) (v 16) ;; .store (v 10 +' k 2) (v 18) ;;
  .store (v 10 +' k 3) (v 17) ;; .store (v 10 +' k 4) (v 12 *' v 14) ;;
  .store (v 10 +' k 5) (v 19 *' v 11) ;; .skip

/-- The rest of the site: the last three stores and the register updates. -/
def wbD0RestB : Stmt :=
  .set 22 (v 13) ;; .ite (v 21 =' k 4) (.set 22 (k 0) ;; .skip) .skip ;;
  .store (v 10 +' k 6) (v 22) ;;
  .store (v 10 +' k 7) (v 20) ;; .store (v 10 +' k 8) (v 5 +' (k 16 *' (v 21 +' v 7))) ;;
  .set 10 (v 10 +' k 16) ;; .set 11 (v 11 *' k 4) ;; .set 13 (v 13 *' v 16) ;; .set 12 (v 12 *' k 12) ;;
  .set 9 (v 9 +' k 1) ;; .ite (v 9 =' v 0) (.set 9 (k 0) ;; .skip) .skip

/-- One store on a frame. -/
macro "d0store " b:term:max z:term:max : tactic =>
  `(tactic| (refine IEnds.storeToThen $b $z ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, (by omega)⟩ (by d0reads) (by d0reads) (by simp [Expr.cost] <;> omega) ?_))

/-- The nine words of a site row. -/
def wbD0RowF (cin cout cre clo om cm ym sg mp : ℕ) (i : ℕ) : ℤ :=
  ([(cin : ℤ), cout, cre, clo, om, cm, ym, sg, mp] : List ℤ).getD i 0

theorem wbD0_restA_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul wc Bw ym sg mp : ℕ}
    {a22 : ℤ} (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) (hom : omul ≤ 3)
    (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0RestA ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22), μ⟩ r 100
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22) ∧
      WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) ym sg mp) 0 6 μ σ'.mem r r' := by
  have hspw : ((sp+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((sp+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspace
    omega
  have hcm : wbD0CCm wc s ≤ 2 := by unfold wbD0CCm; split_ifs <;> omega
  have hc1 : wbD0CCm wc s*pw4 ≤ Bw := by nlinarith
  have hc3 : om12*omul ≤ Bw := by nlinarith
  have f1 : (((wbD0CCm wc s : ℕ) : ℤ)*pw4) ≤ lim.word := by
    have : ((wbD0CCm wc s*pw4 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc1
    push_cast at this; omega
  have f1' : 0 ≤ (((wbD0CCm wc s : ℕ) : ℤ)*pw4) := by positivity
  have f3 : (((om12 : ℕ) : ℤ)*omul) ≤ lim.word := by
    have : ((om12*omul : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc3
    push_cast at this; omega
  have f3' : 0 ≤ (((om12 : ℕ) : ℤ)*omul) := by positivity
  unfold wbD0RestA wbD0Fr
  d0store sp (((wbD0CIn wc s : ℕ)) : ℤ)
  d0store (sp+1) (((wbD0COut wc : ℕ)) : ℤ)
  d0store (sp+2) (((wbD0CRe wc : ℕ)) : ℤ)
  d0store (sp+3) (((wbD0CLo wc s : ℕ)) : ℤ)
  d0store (sp+4) (((om12*omul : ℕ)) : ℤ)
  d0store (sp+5) (((wbD0CCm wc s*pw4 : ℕ)) : ℤ)
  refine IEnds.skip ⟨rfl, fun z hz => ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [Function.update_apply, wbD0RowF]
    interval_cases q <;> simp
  · intro x hx; simp [hx]
  · interval_cases q <;> simp

theorem IEnds.d0iteThen {σ : State} {r : Set ℤ} {T T₁ : ℕ} {c : Cond} {s₁ s₂ s : Stmt}
    {Q Q₁ : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T₁-(c.cost+1)) Q₁)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T₁-(c.cost+1)) Q₁) (hT : c.cost+1 ≤ T₁)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) (hT1 : T₁ ≤ T) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q :=
  IEnds.seq T₁ (IEnds.ite hs hr h₁ h₂ hT) h hT1

theorem wbD0_restB_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul wc Bw : ℕ}
    {a22 : ℤ} (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) (hjx : jx < k) (hkw : (k : ℤ)+1 ≤ lim.word)
    (hyp : yp ≤ pw4) (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hmt : mt+96 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0RestB ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22), μ⟩ r 200
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j (if jx+1 = k then 0 else jx+1) (sp+16) (pw4*4)
        (om12*12) (yp*wbD0COut wc) omul (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc)
        (wbD0CCm wc s) (wbD0CSg wc) wc (if wc = 4 then 0 else yp : ℕ)) ∧
      WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) (if wc = 4 then 0 else yp) (wbD0CSg wc) (mt+16*(wc+s))) 6 3 μ σ'.mem r r' := by
  have hspw : ((sp+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((sp+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspace
    omega
  have hmtw : ((mt+96 : ℕ) : ℤ) ≤ lim.word := by
    have : ((mt+96 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hmt
    omega
  have hco : wbD0COut wc ≤ 4 := by unfold wbD0COut; split_ifs <;> omega
  have hc2 : yp*wbD0COut wc ≤ Bw := by nlinarith
  have f2 : (((yp : ℕ) : ℤ)*(wbD0COut wc : ℕ)) ≤ lim.word := by
    have : ((yp*wbD0COut wc : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc2
    push_cast at this; omega
  have f2' : 0 ≤ (((yp : ℕ) : ℤ)*(wbD0COut wc : ℕ)) := by positivity
  have hpw' : (pw4 : ℤ)*4 ≤ lim.word := by
    have : ((pw4*4 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hpw
    push_cast at this; omega
  have hom' : (om12 : ℤ)*12 ≤ lim.word := by
    have : ((om12*12 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hom12
    push_cast at this; omega
  unfold wbD0RestB wbD0Fr
  d0set (((yp : ℕ)) : ℤ)
  refine IEnds.d0iteThen (T₁ := 20) (Q₁ := fun σ' r' => σ' = ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, s, j, jx, sp, pw4, om12, yp, omul,
      (wbD0CIn wc s : ℕ), (wbD0COut wc : ℕ), (wbD0CLo wc s : ℕ), (wbD0CRe wc : ℕ), (wbD0CCm wc s : ℕ), (wbD0CSg wc : ℕ), wc,
      ((if wc = 4 then 0 else yp : ℕ) : ℤ)], μ⟩ ∧ r' = r) ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · simp [Cond.Safe, Expr.Safe, Expr.val, frame]; omega
  · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : wc = 4 := by exact_mod_cast h4
    subst h4'
    refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
    simp only [setLocal]
    exact IEnds.skip ⟨by simp, rfl⟩
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : wc ≠ 4 := by exact_mod_cast h4
    exact IEnds.skip ⟨by simp [h4'], rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    d0store (sp+6) (((if wc = 4 then 0 else yp : ℕ)) : ℤ)
    d0store (sp+7) (((wbD0CSg wc : ℕ)) : ℤ)
    d0store (sp+8) (((mt+16*(wc+s) : ℕ)) : ℤ)
    d0set (((sp+16 : ℕ)) : ℤ)
    d0set (((pw4*4 : ℕ)) : ℤ)
    d0set (((yp*wbD0COut wc : ℕ)) : ℤ)
    d0set (((om12*12 : ℕ)) : ℤ)
    d0set (((jx+1 : ℕ)) : ℤ)
    have hWr : WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) (if wc = 4 then 0 else yp) (wbD0CSg wc) (mt+16*(wc+s))) 6 3 μ
        (Function.update (Function.update (Function.update μ (sp + 6) ((if wc = 4 then 0 else yp : ℕ) : ℤ))
          (sp + 7) (wbD0CSg wc : ℕ)) (sp + 8) ((mt + 16 * (wc + s) : ℕ) : ℤ)) r'
        (insert (((sp + 8 : ℕ)) : ℤ) (insert (((sp + 7 : ℕ)) : ℤ) (insert (((sp + 6 : ℕ)) : ℤ) r'))) := by
      refine ⟨fun z hz => ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · simp only [Function.update_apply, wbD0RowF]
        interval_cases q <;> simp
      · intro x hx; simp [hx]
      · interval_cases q <;> simp only [Set.mem_insert_iff] <;> push_cast <;> simp
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h5
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h5
      have h5' : jx+1 = k := by exact_mod_cast h5
      refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
      simp only [setLocal]
      exact IEnds.skip ⟨by simp [h5'], hWr⟩
    · intro h5
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h5
      have h5' : ¬ jx+1 = k := by exact_mod_cast h5
      exact IEnds.skip ⟨by simp [h5'], hWr⟩

/-- One site. -/
def wbD0Body : Stmt := wbD0Class ;; wbD0RestA ;; wbD0RestB

theorem wbD0_body_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul Bw : ℕ}
    {a b c d' e f g h : ℤ} {Jb : Bool} (hs : s < 2) (hob : ob < 2)
    (hJ : jx < W → μ (jf+jx) = if Jb then 1 else 0) (hL : jx < W → ((jf+jx : ℕ) : ℤ) ∈ r)
    (hsp : jx < W → jf+jx < lim.space) (hjx : jx < k) (hkw : (k : ℤ)+1 ≤ lim.word) (hom : omul ≤ 3)
    (hyp : yp ≤ pw4) (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hmt : mt+96 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Body ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul a b c d' e f g h), μ⟩ r 400
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j (if jx+1 = k then 0 else jx+1) (sp+16) (pw4*4)
        (om12*12) (yp*wbD0COut (wbD0Wc s ob jx W Jb)) omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb)) (wbD0CLo (wbD0Wc s ob jx W Jb) s)
        (wbD0CRe (wbD0Wc s ob jx W Jb)) (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb))
        (wbD0Wc s ob jx W Jb) (if wbD0Wc s ob jx W Jb = 4 then 0 else yp : ℕ)) ∧
      WrR sp (wbD0RowF (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CRe (wbD0Wc s ob jx W Jb)) (wbD0CLo (wbD0Wc s ob jx W Jb) s) (om12*omul)
        (wbD0CCm (wbD0Wc s ob jx W Jb) s*pw4) (if wbD0Wc s ob jx W Jb = 4 then 0 else yp)
        (wbD0CSg (wbD0Wc s ob jx W Jb)) (mt+16*(wbD0Wc s ob jx W Jb+s))) 0 9 μ σ'.mem r r' := by
  have hwc := wbD0_wc_cases s ob jx W Jb
  unfold wbD0Body
  refine IEnds.seq 100 (wbD0_class_iends hs hob hJ hL hsp hw16 hsw) ?_ (by omega)
  rintro σ' r' ⟨rfl, hm, hl⟩
  obtain ⟨loc, mem⟩ := σ'
  simp only at hm hl
  subst hm
  have hl' : loc = frame _ := hl
  subst hl'
  refine IEnds.seq 100 (wbD0_restA_iends (ym := if wbD0Wc s ob jx W Jb = 4 then 0 else yp) (sg := wbD0CSg (wbD0Wc s ob jx W Jb)) (mp := mt+16*(wbD0Wc s ob jx W Jb+s)) hs hwc hom hpw hom12 hBw hspace hsw hw16) ?_ (by omega)
  rintro σ' r'' ⟨hl1, hW1⟩
  obtain ⟨loc, mem⟩ := σ'
  simp only at hl1
  subst hl1
  refine (wbD0_restB_iends hs hwc hjx hkw hyp hpw hom12 hBw hspace hmt hsw hw16).mono (by omega) ?_
  rintro σ' r''' ⟨hl2, hW2⟩
  exact ⟨hl2, by simpa using WrR.trans hW1 hW2⟩


/-! ## The loop invariant -/

/-- The window index register of site `j` of a half. -/
def wbD0Jx (k t j : ℕ) : ℕ := (j+k-t)%k

/-- The running product of the output radices. -/
def wbD0Yp (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  wbPre (fun q => wbRout (wbCls k W opp t J q)) p

/-- The site row of `p` at `st+16p`. -/
def wbD0Row (μ : ℕ → ℤ) (r : Set ℤ) (st k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (mt p : ℕ) : Prop :=
  (∀ i < 9, ((st+16*p+i : ℕ) : ℤ) ∈ r) ∧
    μ (st+16*p) = (wbRin (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+1) = (wbRout (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+2) = (wbReS k W opp t p : ℤ) ∧
    μ (st+16*p+3) = (wbLo (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+4) = (wbOmega k p : ℤ) ∧
    μ (st+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
    μ (st+16*p+6) = (wbYm k W opp t J p : ℤ) ∧
    μ (st+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
    μ (st+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ)

theorem wbD0Row_tab {μ : ℕ → ℤ} {r : Set ℤ} {st k W : ℕ} {opp : Bool} {t : ℕ} {J : ℕ → Bool} {mt : ℕ} :
    WBSiteTabAt μ r st k W opp t J mt ↔ ∀ p < 2*k, wbD0Row μ r st k W opp t J mt p := Iff.rfl

theorem wbD0Row_mono {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {st k W : ℕ} {opp : Bool} {t : ℕ} {J : ℕ → Bool}
    {mt p sp : ℕ} (h : wbD0Row μ r st k W opp t J mt p) (hr : r ⊆ r') (hsp : st+16*p+9 ≤ sp)
    (hμ : ∀ z, (z < sp ∨ sp+9 ≤ z) → μ' z = μ z) : wbD0Row μ' r' st k W opp t J mt p := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun i hi => hr (h0 i hi), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hμ _ (Or.inl (by omega))]; assumption) | skip

/-- The values written for site `s*k+j` are the site row. -/
theorem wbD0_row_of {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {k W t s j jx sp mt st pw4 om12 yp omul : ℕ}
    {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) (hjx : jx = wbD0Jx k t j)
    (hsp : sp = st+16*(s*k+j)) (hpw : pw4 = 4^(s*k+j)) (hom : om12 = 12^j)
    (hyp : yp = wbD0Yp k W opp t J (s*k+j)) (homul : omul = if s = 0 then 3 else 1)
    (hW : WrR sp (wbD0RowF
        (wbD0CIn (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s)
        (wbD0COut (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (wbD0CRe (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (wbD0CLo (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s) (om12*omul)
        (wbD0CCm (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s*pw4)
        (if wbD0Wc s (if opp then 1 else 0) jx W (J jx) = 4 then 0 else yp)
        (wbD0CSg (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (mt+16*(wbD0Wc s (if opp then 1 else 0) jx W (J jx)+s))) 0 9 μ μ' r r') :
    wbD0Row μ' r' st k W opp t J mt (s*k+j) := by
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
  have hwc := wbD0_wc_cases s (if opp then 1 else 0) jx W (J jx)
  have hcl : wbCls k W opp t J (s*k+j) = wbD0Wc s (if opp then 1 else 0) jx W (J jx) + s := by
    rw [wbD0_cls hs hj]; subst hjx; rfl
  have hre := wbD0_reS (k := k) (W := W) (t := t) (opp := opp) hs hj
  have hcm := wbD0_cmS (k := k) (W := W) (t := t) (opp := opp) hs hj
  have hom' := wbD0_omega (k := k) hs hj
  have hym := wbD0_ym (k := k) (W := W) (t := t) (opp := opp) (J := J) (yp := yp) hs hj (by rw [hyp]; rfl)
  have hsg := wbD0_sg (k := k) (W := W) (t := t) (opp := opp) (J := J) hs hj
  have hjx' : jx = (j+k-t)%k := hjx
  rw [← hjx'] at hre hcm hym hsg
  generalize hwcdef : wbD0Wc s (if opp then 1 else 0) jx W (J jx) = wc at *
  have v0 := hW2 0 (by norm_num)
  have v1 := hW2 1 (by norm_num)
  have v2 := hW2 2 (by norm_num)
  have v3 := hW2 3 (by norm_num)
  have v4 := hW2 4 (by norm_num)
  have v5 := hW2 5 (by norm_num)
  have v6 := hW2 6 (by norm_num)
  have v7 := hW2 7 (by norm_num)
  have v8 := hW2 8 (by norm_num)
  have m : ∀ q < 9, ((st+16*(s*k+j)+q : ℕ) : ℤ) ∈ r' := fun q hq => by
    have := hW4 q hq; rw [hsp] at this; simpa using this
  simp only [wbD0RowF, List.getD_cons_succ, List.getD_cons_zero, Nat.zero_add, Nat.add_zero] at v0 v1 v2 v3 v4 v5 v6 v7 v8
  have hcond : wc = 0 ↔ ¬ ((s = if opp then 1 else 0) ∧ jx < W) := by
    unfold wbD0Wc at hwcdef
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · by_cases h2 : J jx = true <;> simp [h1, h2] at hwcdef <;> simp [← hwcdef, h1]
    · simp [h1] at hwcdef; simp [← hwcdef, h1]
  unfold wbD0Row
  rw [← hsp] at m ⊢
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl, v0, wbD0_rin wc s hs hwc]; rfl
  · rw [hcl, v1, wbD0_rout wc s hs hwc]; rfl
  · rw [hre, v2]; unfold wbD0CRe
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · have : ¬ wc = 0 := fun h => (hcond.1 h) h1
      simp [h1, this]
    · have := hcond.2 h1
      simp [h1, this]
  · rw [hcl, v3, wbD0_lo wc s hs hwc]; rfl
  · rw [hom', v4, homul, hom]; push_cast; ring
  · rw [hcm, v5, hpw]; unfold wbD0CCm
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · have : ¬ wc = 0 := fun h => (hcond.1 h) h1
      simp [h1, this]
    · have := hcond.2 h1
      simp [h1, this]
  · rw [hym, v6]
  · rw [hsg, v7]; rfl
  · rw [hcl, v8]


/-- The loop invariant of a half. -/
def WBD0Inv (k W t jf mt st s ob omul : ℕ) (opp : Bool) (J : ℕ → Bool) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ j8 : ℕ, ∃ a b c d' e f g h : ℤ, σ.loc = frame (wbD0Fr k W ob t jf mt st s j8 (wbD0Jx k t j) (st+16*(s*k+j))
      (4^(s*k+j)) (12^j) (wbD0Yp k W opp t J (s*k+j)) omul a b c d' e f g h)) ∧
  (∀ p < s*k+j, wbD0Row σ.mem r st k W opp t J mt p) ∧
  (∀ z, (z < st+16*(s*k) ∨ st+16*(s*k+j) ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r

theorem wbD0_pow_facts {k s j : ℕ} (hs : s < 2) (hj : j < k) :
    4^(s*k+j)*4 ≤ 16^k ∧ 12^j*12 ≤ 16^k ∧ s*k+j+1 ≤ 2*k := by
  refine ⟨?_, ?_, by interval_cases s <;> omega⟩
  · have h1 : s*k+j+1 ≤ 2*k := by interval_cases s <;> omega
    calc 4^(s*k+j)*4 = 4^(s*k+j+1) := by rw [pow_succ]
      _ ≤ 4^(2*k) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 16^k := by rw [pow_mul]; norm_num
  · calc 12^j*12 = 12^(j+1) := by rw [pow_succ]
      _ ≤ 12^k := Nat.pow_le_pow_right (by norm_num) hj
      _ ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k

theorem wbD0_word_facts {k W : ℕ} {lim : Limits} (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) :
    ((16^k : ℕ) : ℤ) ≤ lim.word ∧ (k : ℤ)+1 ≤ lim.word ∧ (16 : ℤ) ≤ lim.word := by
  have h1 : 16^k ≤ 16^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : k+1 ≤ 16^(k+1) := by
    have := Nat.lt_two_pow_self (n := k+1)
    have h3 : 2^(k+1) ≤ 16^(k+1) := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h3 : 16 ≤ 16^(k+1) := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have : ((16^k : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  · have : ((k+1 : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this ⊢; omega
  · have : ((16 : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h3
    push_cast at this ⊢; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_round {k W t jf mt st s ob omul j : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {σ : State} {r : Set ℤ} (hs : s < 2) (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k)
    (hWk : W ≤ k) (ht : t < k) (hj : j < k)
    (hJ0 : ∀ i < W, μ0 (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r0)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (homul : omul = if s = 0 then 3 else 1)
    (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r) :
    IEnds lim P d wbD0Body σ r 400 fun σ' r' => σ'.loc 8 = σ.loc 8 ∧
      WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 (j+1) σ' r' := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, hrows, hout, hsub⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hrows hout
  subst hloc
  obtain ⟨hp1, hp2, hp3⟩ := wbD0_pow_facts (k := k) (s := s) (j := j) hs hj
  obtain ⟨hw1, hw2, hw3⟩ := wbD0_word_facts (k := k) (W := W) hw
  have hjxk : wbD0Jx k t j < k := Nat.mod_lt _ (by omega)
  have hobl : ob < 2 := by rw [hob]; split_ifs <;> omega
  have hJm : wbD0Jx k t j < W → mem (jf+wbD0Jx k t j) = if J (wbD0Jx k t j) then 1 else 0 := by
    intro h2
    rw [hout _ (Or.inl (by omega))]; exact hJ0 _ h2
  have hJl : wbD0Jx k t j < W → ((jf+wbD0Jx k t j : ℕ) : ℤ) ∈ r := fun h2 => hsub (hJL _ h2)
  have hb := wbD0_body_iends (lim := lim) (P := P) (d := d) (μ := mem) (r := r) (k := k) (W := W) (ob := ob)
    (t := t) (jf := jf) (mt := mt) (st := st) (s := s) (j := j8) (jx := wbD0Jx k t j) (sp := st+16*(s*k+j))
    (pw4 := 4^(s*k+j)) (om12 := 12^j) (yp := wbD0Yp k W opp t J (s*k+j)) (omul := omul) (Bw := 16^k)
    (a := a) (b := b) (c := c) (d' := d') (e := e) (f := f) (g := g) (h := h) (Jb := J (wbD0Jx k t j)) hs hobl hJm hJl (fun h2 => by omega) hjxk hw2 (by rw [homul]; split_ifs <;> omega)
    (wbD0_pre_le_pow _ (fun q => wbD0_rout_le _) _) hp1 hp2 hw1 (by omega) hmt hsw hw3
  refine hb.mono le_rfl ?_
  rintro σ' r' ⟨hl, hW⟩
  have hjx := wbD0_jx_succ (j := j) (t := t) hk ht
  have hcl : wbCls k W opp t J (s*k+j) = wbD0Wc s ob (wbD0Jx k t j) W (J (wbD0Jx k t j)) + s := by
    rw [wbD0_cls hs hj, hob]; rfl
  have hrow : wbD0Row σ'.mem r' st k W opp t J mt (s*k+j) := by
    subst hob
    exact wbD0_row_of (j := j) (hs := hs) hj rfl rfl rfl rfl rfl homul hW
  have hWr := hW
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
  have e1 : (if wbD0Jx k t j + 1 = k then 0 else wbD0Jx k t j + 1) = wbD0Jx k t (j+1) := hjx
  have e2 : st+16*(s*k+j)+16 = st+16*(s*k+(j+1)) := by ring
  have e3 : 4^(s*k+j)*4 = 4^(s*k+(j+1)) := by rw [← add_assoc, pow_succ]
  have e4 : 12^j*12 = 12^(j+1) := by rw [pow_succ]
  have e5 : wbD0Yp k W opp t J (s*k+j) * wbD0COut (wbD0Wc s ob (wbD0Jx k t j) W (J (wbD0Jx k t j))) =
      wbD0Yp k W opp t J (s*k+(j+1)) := by
    unfold wbD0Yp
    rw [← add_assoc, wbD0_pre_succ, hcl]
    have hwc := wbD0_wc_cases s ob (wbD0Jx k t j) W (J (wbD0Jx k t j))
    rw [wbD0_rout _ s hs hwc]; rfl
  rw [e1, e2, e3, e4, e5] at hl
  refine ⟨by rw [hl]; simp [wbD0Fr, frame], ⟨j8, _, _, _, _, _, _, _, _, hl⟩, ?_, ?_, hsub.trans hW3⟩
  · intro p hp
    by_cases hpj : p < s*k+j
    · exact wbD0Row_mono (sp := st+16*(s*k+j)) (hrows p hpj) hW3 (by omega) (fun z hz => hW1 z (by omega))
    · have : p = s*k+j := by omega
      subst this; exact hrow
  · intro z hz
    rw [hW1 z (by omega)]
    exact hout z (by omega)


end

theorem wbD0Inv_set8 {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r)
    (z : ℕ) : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j ⟨Function.update σ.loc 8 (z : ℤ), σ.mem⟩ r := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, h2, h3, h4⟩ := hI
  refine ⟨⟨z, a, b, c, d', e, f, g, h, ?_⟩, h2, h3, h4⟩
  show Function.update σ.loc 8 (z : ℤ) = _
  rw [hloc, update_frame_setLocal]
  simp [wbD0Fr]

theorem wbD0Inv_loc0 {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r) :
    σ.loc 0 = k ∧ ∃ j8 : ℕ, σ.loc 8 = j8 := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, h2, h3, h4⟩ := hI
  rw [hloc]
  exact ⟨by simp [wbD0Fr, frame], j8, by simp [wbD0Fr, frame]⟩

/-- One half of the site loop. -/
def wbD0Half : Stmt := Stmt.for 8 (v 0) wbD0Body

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_half_iends {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {σ : State} {r : Set ℤ} (hs : s < 2) (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k)
    (hWk : W ≤ k) (ht : t < k)
    (hJ0 : ∀ i < W, μ0 (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r0)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (homul : omul = if s = 0 then 3 else 1)
    (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 0 σ r) :
    IEnds lim P d wbD0Half σ r (408*k+6) fun σ' r' => WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 k σ' r' := by
  obtain ⟨hl0, -⟩ := wbD0Inv_loc0 hI
  have hkw : (k : ℤ) ≤ lim.word := by
    have := (wbD0_word_facts (k := k) (W := W) hw).2.1; omega
  refine IEnds.for (fun j σ' r' => WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ' r') k 400 ?_ ?_ ?_ ?_ hkw
    (by simp [Expr.cost]; omega)
  · exact wbD0Inv_set8 hI 0
  · intro j σ' r' hj hc hIj
    obtain ⟨-, j8, hj8⟩ := wbD0Inv_loc0 hIj
    refine (wbD0_round (lim := lim) (P := P) (d := d) hs hob hk hWk ht hj hJ0 hJL hjf hst hmt hw hsw homul hIj).mono le_rfl ?_
    intro σ'' r'' ⟨h8, hI'⟩
    refine ⟨?_, ?_⟩
    · rw [h8]; exact hc
    · have := wbD0Inv_set8 hI' (j+1)
      simpa using this
  · intro σ' r' _ h
    exact h
  · intro j σ' r' hj hc hIj
    obtain ⟨hl0', -⟩ := wbD0Inv_loc0 hIj
    exact ⟨trivial, by simp [Expr.val, hl0'], trivial⟩

end


/-- The site loop: setup and the two halves. -/
def wbD0Main : Stmt :=
  .set 9 (k 0) ;; .ite (v 3 =' k 0) .skip (.set 9 (v 0 -' v 3) ;; .skip) ;;
  .set 10 (v 6) ;; .set 11 (k 1) ;; .set 13 (k 1) ;; .set 7 (k 0) ;; .set 12 (k 1) ;; .set 14 (k 3) ;;
  wbD0Half ;;
  .set 7 (k 1) ;; .set 12 (k 1) ;; .set 14 (k 1) ;;
  wbD0Half

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_init_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st : ℕ} (hk : 1 ≤ k) (ht : t < k)
    (hkw : (k : ℤ)+1 ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hst : st ≤ lim.space) (rest : Stmt) {T : ℕ} {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d rest ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ), st, 1, 1, 1, 3], μ⟩ r (T-60) Q)
    (hT : 60 ≤ T) :
    IEnds lim P d (.set 9 (Light.k 0) ;; .ite (v 3 =' Light.k 0) .skip (.set 9 (v 0 -' v 3) ;; .skip) ;;
      .set 10 (v 6) ;; .set 11 (Light.k 1) ;; .set 13 (Light.k 1) ;; .set 7 (Light.k 0) ;; .set 12 (Light.k 1) ;;
      .set 14 (Light.k 3) ;; rest) ⟨frame [(k : ℤ), W, ob, t, jf, mt, st], μ⟩ r T Q := by
  have hc : ((3 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hstw : (st : ℤ) ≤ lim.word := by exact_mod_cast (show (st : ℤ) ≤ lim.space by exact_mod_cast hst) |>.trans hsw
  refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]; omega) ?_
  simp only [setLocal]
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ)], μ⟩ ∧ r' = r)
    ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
  · simp [Cond.Safe, Expr.Safe, Expr.val, frame]; omega
  · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : t = 0 := by exact_mod_cast h4
    subst h4'
    refine IEnds.skip ⟨?_, rfl⟩
    simp [wbD0Jx]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : t ≠ 0 := by exact_mod_cast h4
    refine IEnds.setToThen (((k - t : ℕ)) : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
    simp only [setLocal]
    refine IEnds.skip ⟨?_, rfl⟩
    have : wbD0Jx k t 0 = k - t := by
      unfold wbD0Jx; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp [this]
  · rintro σ' r' ⟨rfl, rfl⟩
    d0set (st : ℤ)
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    d0set (0 : ℤ)
    d0set (1 : ℤ)
    d0set (3 : ℤ)
    refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]
    omega

end


theorem wbD0_jx_wrap {k t : ℕ} (ht : t < k) : wbD0Jx k t k = wbD0Jx k t 0 := by
  unfold wbD0Jx
  have : k+k-t = (0+k-t)+k := by omega
  rw [this, Nat.add_mod_right]

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD0_main_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st : ℕ} {opp : Bool} {J : ℕ → Bool}
    (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k) (hWk : W ≤ k) (ht : t < k)
    (hJ0 : ∀ i < W, μ (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Main ⟨frame [(k : ℤ), W, ob, t, jf, mt, st], μ⟩ r (1000*(k+1)) fun σ' r' =>
      r ⊆ r' ∧ (∀ z, (z < st ∨ st+32*k ≤ z) → σ'.mem z = μ z) ∧
      WBSiteTabAt σ'.mem r' st k W opp t J mt := by
  obtain ⟨hw1, hw2, hw3⟩ := wbD0_word_facts (k := k) (W := W) hw
  unfold wbD0Main
  refine wbD0_init_iends hk ht hw2 hw3 hsw (by omega) _ ?_ (by omega)
  refine IEnds.seq (408*k+6) (Q₁ := fun σ' r' => WBD0Inv k W t jf mt st 0 ob 3 opp J μ r k σ' r') ?_ ?_ (by omega)
  · refine wbD0_half_iends (by norm_num) hob hk hWk ht hJ0 hJL hjf hst hmt hw hsw rfl ?_
    refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩, fun p hp => absurd hp (by omega), fun z _ => rfl, subset_rfl⟩
    have e : wbD0Fr k W ob t jf mt st 0 0 (wbD0Jx k t 0) (st+16*(0*k+0)) (4^(0*k+0)) (12^0)
        (wbD0Yp k W opp t J (0*k+0)) 3 0 0 0 0 0 0 0 0 =
        [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ), st, 1, 1, 1, 3] ++ List.replicate 8 0 := by
      simp [wbD0Fr, wbD0Yp, wbPre]
    rw [e, frame_append_zeros]
  · rintro σ1 r1 hI1
    obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, hrows, hout, hsub⟩ := hI1
    obtain ⟨loc, mem⟩ := σ1
    simp only at hloc hrows hout
    subst hloc
    have hjx := wbD0_jx_wrap (k := k) (t := t) ht
    have hc1 : ((1 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
    unfold wbD0Fr
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    refine (wbD0_half_iends (σ := _) (s := 1) (μ0 := mem) (r0 := r1) (by norm_num) hob hk hWk ht
      (fun i hi => by rw [hout _ (Or.inl (by omega))]; exact hJ0 i hi)
      (fun i hi => hsub (hJL i hi)) hjf hst hmt hw hsw rfl ?_).mono ?_ ?_
    · refine ⟨⟨j8, a, b, c, d', e, f, g, h, ?_⟩, fun p hp => hrows p (by omega), fun z _ => rfl, subset_rfl⟩
      simp only [hjx, wbD0Fr]
      simp
    · simp [Expr.cost]; omega
    · rintro σ2 r2 ⟨-, hrows2, hout2, hsub2⟩
      refine ⟨hsub.trans hsub2, fun z hz => ?_, wbD0Row_tab.2 fun p hp => hrows2 p (by omega)⟩
      rw [hout2 z (by omega), hout z (by omega)]

end

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD0Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D0: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def wbD0Lib (_ : ℕ) : Program := [wbD0Main]

theorem frontierL2WBVO_sites_done : type_of% @frontierL2WBVO_sites := by
  refine ⟨{ lib := wbD0Lib, entry := 0, C := 1000, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live k W t jf mt st opp J hk hWk ht hJ hJL hjf hst hmt hdep hsw hw
  have hb0 : P[base+0]? = some wbD0Main := by
    rw [hInst 0 (by simp [wbD0Lib])]; simp [wbD0Lib]
  refine IMeets.of_body hb0 ?_
  have hob : ((if opp then 1 else 0 : ℕ) : ℤ) = (if opp then 1 else 0 : ℤ) := by cases opp <;> simp
  have hl : [(k : ℤ), (W : ℤ), (if opp then 1 else 0 : ℤ), (t : ℤ), (jf : ℤ), (mt : ℤ), (st : ℤ)] =
      [(k : ℤ), W, ((if opp then 1 else 0 : ℕ) : ℤ), t, jf, mt, st] := by rw [hob]
  rw [hl]
  refine (wbD0_main_iends (lim := lim) (P := P) (d := d) (opp := opp) (J := J) rfl hk hWk ht hJ
    (fun i hi => by
      have := hJL i (by exact_mod_cast Int.natCast_nonneg i) (by exact_mod_cast hi)
      simpa using this)
    hjf hst hmt hw hsw).mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_sites_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Prod` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the code and the product loop

Registers: `0 st, 1 n, 2 Y, 3 b0, 4 stride, 5 dg, 6 N, 7 p, 8 sp, 9 dgt, 10 u, 11 lc, 12 ly, 13 sgn,
14 tmp, 15 carry`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

def wbD3Prod : Stmt :=
  .set 14 (M (v 8 +' k 2)) ;; .set 6 (v 6 *' v 14) ;; .set 8 (v 8 +' k 16) ;; .skip

def wbD3Zero : Stmt := .store (v 5 +' v 7) (k 0) ;; .skip

def wbD3Acc : Stmt :=
  .set 9 (M (v 5 +' v 7)) ;;
  .set 14 (M (v 8 +' k 5)) ;; .set 14 (v 9 *' v 14) ;; .set 11 (v 11 +' v 14) ;;
  .set 14 (M (v 8 +' k 6)) ;; .set 14 (v 9 *' v 14) ;; .set 12 (v 12 +' v 14) ;;
  .ite (M (v 8 +' k 7) =' k 1) (.ite (v 9 =' k 1) (.set 13 (k 0 -' v 13) ;; .skip) .skip) .skip ;;
  .set 8 (v 8 +' k 16) ;; .skip

def wbD3Carry : Stmt :=
  .ite (v 15 =' k 1)
    (.set 9 (M (v 5 +' v 7) +' k 1) ;;
     .ite (v 9 =' M (v 8 +' k 2)) (.store (v 5 +' v 7) (k 0) ;; .skip)
       (.store (v 5 +' v 7) (v 9) ;; .set 15 (k 0) ;; .skip))
    .skip ;; .set 8 (v 8 +' k 16) ;; .skip

def wbD3Body : Stmt :=
  .set 11 (k 0) ;; .set 12 (k 0) ;; .set 13 (k 1) ;; .set 8 (v 0) ;;
  Stmt.for 7 (v 1) wbD3Acc ;;
  .store (v 3 +' (v 4 *' v 11)) (v 13 *' M (v 2 +' v 12)) ;;
  .set 15 (k 1) ;; .set 8 (v 0) ;; Stmt.for 7 (v 1) wbD3Carry

def wbD3Main : Stmt :=
  .set 6 (k 1) ;; .set 8 (v 0) ;; Stmt.for 7 (v 1) wbD3Prod ;; Stmt.for 7 (v 1) wbD3Zero ;;
  Stmt.for 10 (v 6) wbD3Body

/-- The register list. -/
def wbD3Fr (st n Y b0 stride dg N p sp dgt u lc ly sgn tmp car : ℤ) : List ℤ :=
  [st, n, Y, b0, stride, dg, N, p, sp, dgt, u, lc, ly, sgn, tmp, car]

/-- The site table facts. -/
def WBD3Tab (mem : ℕ → ℤ) (r : Set ℤ) (st n : ℕ) (e cm ym sg : ℕ → ℕ) : Prop :=
  ∀ p < n, mem (st+16*p+2) = e p ∧ mem (st+16*p+5) = cm p ∧ mem (st+16*p+6) = ym p ∧
    mem (st+16*p+7) = sg p ∧ (∀ i < 8, 2 ≤ i → ((st+16*p+i : ℕ) : ℤ) ∈ r) ∧ 1 ≤ e p ∧ e p ≤ 4

theorem wbD3_pre_mono (e : ℕ → ℕ) {a b : ℕ} (h : ∀ q < b, 1 ≤ e q) (hab : a ≤ b) :
    wbPre e a ≤ wbPre e b := by
  unfold wbPre
  exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hab)
    (fun q hq _ => h q (Finset.mem_range.mp hq))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A load at a register plus a constant. -/
theorem wbD3_ld {σ : State} {r : Set ℤ} {a c A : ℕ} (h : σ.loc a = A) (hA : A+c < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+c : ℕ) : ℤ) ∈ r) :
    (M (v a +' k c)).Safe lim σ ∧ (M (v a +' k c)).val σ = σ.mem (A+c) ∧
      OracleNativeExpressionReads σ r (M (v a +' k c)) := by
  have e : (σ.loc a + c).toNat = A+c := by rw [h]; omega
  have hv : (M (v a +' k c)).val σ = σ.mem (A+c) := by
    show σ.mem ((σ.loc a + c).toNat) = _
    rw [e]
  refine ⟨?_, hv, ?_⟩
  · refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · show (c : ℤ) ≤ lim.word
      have : (c : ℤ) ≤ lim.space := by exact_mod_cast (show c ≤ lim.space by omega)
      omega
    · show |σ.loc a + c| ≤ lim.word
      rw [h, abs_le]
      have : ((A+c : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hA.le
      push_cast at this
      constructor <;> omega
    · show 0 ≤ σ.loc a + c ∧ σ.loc a + c < lim.space
      rw [h]
      have : ((A+c : ℕ) : ℤ) < lim.space := by exact_mod_cast hA
      push_cast at this
      constructor <;> omega
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    show (σ.loc a + c) ∈ r
    rw [h]; exact_mod_cast hr

/-- A load at the sum of two registers. -/
theorem wbD3_ld2 {σ : State} {r : Set ℤ} {a b A B : ℕ} (ha : σ.loc a = A) (hb : σ.loc b = B)
    (hA : A+B < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+B : ℕ) : ℤ) ∈ r) :
    (M (v a +' v b)).Safe lim σ ∧ (M (v a +' v b)).val σ = σ.mem (A+B) ∧
      OracleNativeExpressionReads σ r (M (v a +' v b)) := by
  have e : (σ.loc a + σ.loc b).toNat = A+B := by rw [ha, hb]; omega
  have hv : (M (v a +' v b)).val σ = σ.mem (A+B) := by
    show σ.mem ((σ.loc a + σ.loc b).toNat) = _
    rw [e]
  refine ⟨?_, hv, ?_⟩
  · refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · show |σ.loc a + σ.loc b| ≤ lim.word
      rw [ha, hb, abs_le]
      have : ((A+B : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hA.le
      push_cast at this
      constructor <;> omega
    · show 0 ≤ σ.loc a + σ.loc b ∧ σ.loc a + σ.loc b < lim.space
      rw [ha, hb]
      have : ((A+B : ℕ) : ℤ) < lim.space := by exact_mod_cast hA
      push_cast at this
      constructor <;> omega
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    show (σ.loc a + σ.loc b) ∈ r
    rw [ha, hb]; exact_mod_cast hr

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD3_prod_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {x7 x9 u lc ly sgn x14 car : ℤ} (hT : WBD3Tab μ r st n e cm ym sg) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Prod)
      ⟨frame (wbD3Fr st n Y b0 stride dg 1 x7 st x9 u lc ly sgn x14 car), μ⟩ r (40*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y7 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e n : ℕ) y7 ((st+16*n : ℕ) : ℤ) x9 u lc ly sgn y14 car) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hc16 : ((16 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hw16
  have hc2 : ((2 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  refine IEnds.for (fun j σ' r' => (∃ y7 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e j : ℕ) y7 ((st+16*j : ℕ) : ℤ) x9 u lc ly sgn y14 car)) ∧ r' = r ∧ σ'.mem = μ) n 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x14, ?_⟩, rfl, rfl⟩
    simp [wbD3Fr, wbPre, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y14, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    unfold wbD3Prod wbD3Fr
    obtain ⟨t2, -, -, -, t7, he, he4⟩ := hT j hj
    have hl := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, ((wbPre e j : ℕ) : ℤ), y7, ((st+16*j : ℕ) : ℤ), x9, u, lc, ly, sgn, y14, car], mem⟩)
      (r := r') (a := 8) (c := 2) (A := st+16*j) (by simp [frame]) (by omega) hsw
      (by have := t7 2 (by omega) (by omega); simpa using this)
    have hN1 : wbPre e (j+1) ≤ wbPre e n := wbD3_pre_mono e (fun q hq => (hT q hq).2.2.2.2.2.1) (by omega)
    have hN2 : (wbPre e j : ℤ) * (e j : ℤ) ≤ lim.word := by
      have : ((wbPre e (j+1) : ℕ) : ℤ) ≤ lim.word := by
        have : ((wbPre e (j+1) : ℕ) : ℤ) ≤ ((wbPre e n : ℕ) : ℤ) := by exact_mod_cast hN1
        omega
      rw [wbD0_pre_succ] at this; push_cast at this; exact this
    have hN3 : 0 ≤ (wbPre e j : ℤ) * (e j : ℤ) := by positivity
    have hN4 : (wbPre e (j+1) : ℤ) = (wbPre e j : ℤ) * (e j : ℤ) := by rw [wbD0_pre_succ]; push_cast; ring
    have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
      omega
    refine IEnds.setToThen ((e j : ℕ) : ℤ) ⟨hl.1, by rw [hl.2.1]; exact t2⟩ hl.2.2 (by simp [Expr.cost]) ?_
    simp only [setLocal]
    d0set (((wbPre e (j+1) : ℕ)) : ℤ)
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨?_, ?_⟩
    · simp [frame, wbD3Fr] at hc ⊢
      exact hc
    · refine ⟨⟨((j+1 : ℕ) : ℤ), ((e j : ℕ) : ℤ), ?_⟩, rfl, rfl⟩
      show Function.update _ 7 _ = _
      rw [update_frame_setLocal]
      simp [wbD3Fr]
  · intro σ' r' _ h
    exact ⟨h.2.1, h.2.2, h.1⟩
  · rintro j σ' r' hj hc ⟨⟨y7, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end


theorem wbD3_wr_step {dg j : ℕ} {F : ℕ → ℤ} {μ mem : ℕ → ℤ} {r r' : Set ℤ} (v : ℤ) (hv : v = F j)
    (h : WrR dg F 0 j μ mem r r') :
    WrR dg F 0 (j+1) μ (Function.update mem (dg+j) v) r (insert (((dg+j : ℕ)) : ℤ) r') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun z hz => ?_, fun q hq => ?_, h3.trans (Set.subset_insert _ _), fun q hq => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact h1 z (by omega)
  · by_cases hqj : q = j
    · subst hqj; simp [hv]
    · rw [Function.update_of_ne (by omega)]
      simpa using h2 q (by omega)
  · by_cases hqj : q = j
    · subst hqj; simp
    · exact Set.mem_insert_of_mem _ (by simpa using h4 q (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD3_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ}
    {N x7 sp x9 u lc ly sgn x14 car : ℤ} (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Zero)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 sp x9 u lc ly sgn x14 car), μ⟩ r (40*n+20)
      fun σ' r' => (∃ y7 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 sp x9 u lc ly sgn x14 car)) ∧
        WrR dg (fun _ => 0) 0 n μ σ'.mem r r' := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y7 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 sp x9 u lc ly sgn x14 car)) ∧
      WrR dg (fun _ => 0) 0 j μ σ'.mem r r') n 13 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbD3Fr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbD3Fr] at hc
    unfold wbD3Zero wbD3Fr
    have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
      omega
    d0store (dg+j) (0 : ℤ)
    refine IEnds.skip ⟨hc, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 7 _ = _
      rw [update_frame_setLocal]
      simp [wbD3Fr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y7, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Acc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the accumulation loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := M(v a + k c) ; s` on a frame. -/
theorem IEnds.d3ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x a c A : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (h : l.getD a 0 = A) (hA : A+c < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+c : ℕ) : ℤ) ∈ r) (hz : μ (A+c) = z) (hT : 5 ≤ T)
    (cont : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' k c)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have hl := wbD3_ld (lim := lim) (σ := ⟨frame l, μ⟩) (r := r) (a := a) (c := c) (A := A)
    (by simpa [frame] using h) hA hsw hr
  refine IEnds.setToThen z ⟨hl.1, by rw [hl.2.1]; exact hz⟩ hl.2.2 (by simp [Expr.cost]; omega) ?_
  exact cont.mono (by simp [Expr.cost]) (fun _ _ h => h)

/-- `x := M(v a + v b) ; s` on a frame. -/
theorem IEnds.d3ld2Then {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x a b A B : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (ha : l.getD a 0 = A) (hb : l.getD b 0 = B)
    (hA : A+B < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+B : ℕ) : ℤ) ∈ r)
    (hz : μ (A+B) = z) (hT : 5 ≤ T)
    (cont : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' v b)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame l, μ⟩) (r := r) (a := a) (b := b) (A := A) (B := B)
    (by simpa [frame] using ha) (by simpa [frame] using hb) hA hsw hr
  refine IEnds.setToThen z ⟨hl.1, by rw [hl.2.1]; exact hz⟩ hl.2.2 (by simp [Expr.cost]; omega) ?_
  exact cont.mono (by simp [Expr.cost]) (fun _ _ h => h)

end


section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The partial sum of digit times weight. -/
def wbD3Ps (e w : ℕ → ℕ) (u j : ℕ) : ℕ := ∑ p ∈ range j, wbDig e u p*w p

set_option maxHeartbeats 4000000 in
theorem wbD3_acc_round {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 x14 car : ℤ} {u j : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word) (hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word)
    (hj : j < n) (y7 y9 y14 : ℤ) (hy7 : y7 = j) :
    IEnds lim P d wbD3Acc ⟨frame (wbD3Fr st n Y b0 stride dg N y7 ((st+16*j : ℕ) : ℤ) y9 u
        ((wbD3Ps e cm u j : ℕ) : ℤ) ((wbD3Ps e ym u j : ℕ) : ℤ) (wbD3SgnP e sg u j) y14 car), mem⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = mem ∧ ∃ z9 z14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*(j+1) : ℕ) : ℤ) z9 u ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ((wbD3Ps e ym u (j+1) : ℕ) : ℤ)
        (wbD3SgnP e sg u (j+1)) z14 car) := by
  obtain ⟨t2, t5, t6, t7, tl, he, he4⟩ := hT j hj
  obtain ⟨d1, d2⟩ := hD j hj
  have hpre1 : wbD3Ps e cm u (j+1) ≤ wbLin n e cm u := wbD3_lin_prefix_le n e cm u (j+1) (by omega)
  have hpre2 : wbD3Ps e ym u (j+1) ≤ wbLin n e ym u := wbD3_lin_prefix_le n e ym u (j+1) (by omega)
  have hps1 : wbD3Ps e cm u (j+1) = wbD3Ps e cm u j + wbDig e u j * cm j := by
    unfold wbD3Ps; rw [Finset.sum_range_succ]
  have hps2 : wbD3Ps e ym u (j+1) = wbD3Ps e ym u j + wbDig e u j * ym j := by
    unfold wbD3Ps; rw [Finset.sum_range_succ]
  have hw1 : ((wbDig e u j * cm j : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbDig e u j * cm j : ℕ) : ℤ) ≤ ((wbLin n e cm u : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hw2 : ((wbDig e u j * ym j : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbDig e u j * ym j : ℕ) : ℤ) ≤ ((wbLin n e ym u : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hw3 : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ ((wbLin n e cm u : ℕ) : ℤ) := by exact_mod_cast hpre1
    omega
  have hw4 : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ ((wbLin n e ym u : ℕ) : ℤ) := by exact_mod_cast hpre2
    omega
  have hm1 : (((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ)) ≤ lim.word := by exact_mod_cast hw1
  have hm2 : (((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ)) ≤ lim.word := by exact_mod_cast hw2
  have hm1' : 0 ≤ (((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ)) := by positivity
  have hm2' : 0 ≤ (((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ)) := by positivity
  have hs1 : ((wbD3Ps e cm u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ lim.word := hw3
    rw [hps1] at this; push_cast at this; exact this
  have hs2 : ((wbD3Ps e ym u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ lim.word := hw4
    rw [hps2] at this; push_cast at this; exact this
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  have hc16 : ((16 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hw16
  have hps1z : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) = ((wbD3Ps e cm u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ) := by
    rw [hps1]; push_cast; ring
  have hps2z : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) = ((wbD3Ps e ym u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ) := by
    rw [hps2]; push_cast; ring
  have hsgn : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j * (if sg j = 1 ∧ wbDig e u j = 1 then -1 else 1) := by
    unfold wbD3SgnP; rw [Finset.prod_range_succ]
  have hsgb : -1 ≤ wbD3SgnP e sg u j ∧ wbD3SgnP e sg u j ≤ 1 := by
    rcases wbD3_sgn_abs e sg u j with h | h <;> rw [h] <;> omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD3Acc wbD3Fr
  subst hy7
  refine IEnds.d3ld2Then _ (A := dg) (B := j) (by simp) (by simp) (by omega) hsw d2 d1 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ldThen _ (A := st+16*j) (by simp) (by omega) hsw (by simpa using tl 5 (by omega) (by omega)) t5 (by norm_num) ?_
  simp only [setLocal]
  d0set (((wbDig e u j * cm j : ℕ)) : ℤ)
  d0set (((wbD3Ps e cm u (j+1) : ℕ)) : ℤ)
  refine IEnds.d3ldThen _ (A := st+16*j) (by simp) (by omega) hsw (by simpa using tl 6 (by omega) (by omega)) t6 (by norm_num) ?_
  simp only [setLocal]
  d0set (((wbDig e u j * ym j : ℕ)) : ℤ)
  d0set (((wbD3Ps e ym u (j+1) : ℕ)) : ℤ)
  have hld7 := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
      ((wbDig e u j : ℕ) : ℤ), u, ((wbD3Ps e cm u (j+1) : ℕ) : ℤ), ((wbD3Ps e ym u (j+1) : ℕ) : ℤ),
      wbD3SgnP e sg u j, ((wbDig e u j * ym j : ℕ) : ℤ), car], mem⟩) (r := r) (a := 8) (c := 7) (A := st+16*j)
    (by simp [frame]) (by omega) hsw (by simpa using tl 7 (by omega) (by omega))
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ),
      ((st+16*j : ℕ) : ℤ), ((wbDig e u j : ℕ) : ℤ), u, ((wbD3Ps e cm u (j+1) : ℕ) : ℤ),
      ((wbD3Ps e ym u (j+1) : ℕ) : ℤ), wbD3SgnP e sg u (j+1), ((wbDig e u j * ym j : ℕ) : ℤ), car], mem⟩ ∧ r' = r)
    ⟨hld7.1, hz1⟩ ⟨hld7.2.2, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    simp only [Cond.Holds] at h1
    rw [hld7.2.1] at h1
    have h1' : sg j = 1 := by
      have := t7; simp [Expr.val] at h1; rw [this] at h1; exact_mod_cast h1
    refine IEnds.ite ⟨by simp [Expr.Safe, Expr.val, frame, wbD3Fr], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : wbDig e u j = 1 := by exact_mod_cast h2
      have hsg' : wbD3SgnP e sg u (j+1) = -wbD3SgnP e sg u j := by rw [hsgn]; simp [h1', h2']
      refine IEnds.setToThen (-wbD3SgnP e sg u j) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
      simp only [setLocal]
      rw [← hsg']
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : ¬ wbDig e u j = 1 := by exact_mod_cast h2
      have hsg' : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j := by rw [hsgn]; simp [h2']
      rw [hsg']
      exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    simp only [Cond.Holds] at h1
    rw [hld7.2.1] at h1
    have h1' : ¬ sg j = 1 := by
      intro h; apply h1; simp [Expr.val]; rw [t7]; exact_mod_cast h
    have hsg' : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j := by rw [hsgn]; simp [h1']
    rw [hsg']
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, ((wbDig e u j : ℕ) : ℤ), ((wbDig e u j * ym j : ℕ) : ℤ), ?_⟩
    simp [wbD3Fr]

end


section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_acc_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 x14 car : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word) (hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Acc)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 st x9 u 0 0 1 x14 car), mem⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = mem ∧ ∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*n : ℕ) : ℤ) y9 u ((wbLin n e cm u : ℕ) : ℤ) ((wbLin n e ym u : ℕ) : ℤ)
        (wbSgnG n e sg u) y14 car) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*j : ℕ) : ℤ) y9 u ((wbD3Ps e cm u j : ℕ) : ℤ) ((wbD3Ps e ym u j : ℕ) : ℤ)
        (wbD3SgnP e sg u j) y14 car)) ∧ r' = r ∧ σ'.mem = mem) n 80 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x9, x14, ?_⟩, rfl, rfl⟩
    simp [wbD3Fr, wbD3Ps, wbD3SgnP, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD3Fr] at hc
    have hR := wbD3_acc_round (lim := lim) (P := P) (d := d) (N := N) (x7 := 0) (x9 := y9) (x14 := y14) (car := car)
      (Y := Y) (b0 := b0) (stride := stride) hT hD hdg hsp hsw hw16 hlc hly hj y7 y9 y14 hc
    refine (hR.mono le_rfl ?_)
    rintro σ'' r'' ⟨rfl, hm2, z9, z14, hl2⟩
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), z9, z14, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD3Fr, frame, hc]
    · rw [← hc]
      show Function.update σ''.loc 7 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr, hc]
  · intro σ' r' _ h
    obtain ⟨⟨y7, y9, y14, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y7, y9, y14, hl⟩
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Carry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the carry loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_carry_round {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N u lc ly sgn : ℤ} {j c D : ℕ} (hT : WBD3Tab mem r st n e cm ym sg) (hj : j < n)
    (hD : mem (dg+j) = (D : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r) (hDl : D < e j) (hc : c = 0 ∨ c = 1)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (y9 y14 : ℤ) :
    IEnds lim P d wbD3Carry ⟨frame (wbD3Fr st n Y b0 stride dg N j ((st+16*j : ℕ) : ℤ) y9 u lc ly sgn y14 c), mem⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = Function.update mem (dg+j) (wbD3Nd c D (e j)) ∧
        ∃ z9 z14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N j ((st+16*(j+1) : ℕ) : ℤ) z9 u lc ly sgn z14
          (wbD3Nc c D (e j))) := by
  obtain ⟨t2, t5, t6, t7, tl, he, he4⟩ := hT j hj
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  unfold wbD3Carry wbD3Fr
  have hld := wbD3_ld2 (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
      y9, u, lc, ly, sgn, y14, (c : ℤ)], mem⟩) (r := r) (a := 5) (b := 7) (A := dg) (B := j)
    (by simp [frame]) (by simp [frame]) (by omega) hsw (by exact_mod_cast hD.2)
  refine IEnds.d0iteThen (T₁ := 60) (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = Function.update mem (dg+j) (wbD3Nd c D (e j)) ∧
      ∃ z9 : ℤ, σ'.loc = frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        z9, u, lc, ly, sgn, y14, (wbD3Nc c D (e j) : ℕ)])
    ⟨by simp [Cond.Safe, Expr.Safe, frame], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hc1 : c = 1 := by
      simp [Cond.Holds, Expr.val, frame] at h1
      exact_mod_cast h1
    subst hc1
    have hNd : wbD3Nd 1 D (e j) = if D+1 = e j then 0 else D+1 := by simp [wbD3Nd]
    refine IEnds.setToThen ((D+1 : ℕ) : ℤ) ⟨⟨hld.1, by simp [Expr.Safe]; omega, ?_⟩, ?_⟩ ⟨hld.2.2, trivial⟩ (by simp [Expr.cost]) ?_
    · have hv := hld.2.1.trans hD.1
      simp only [Expr.val, Op.eval] at hv ⊢
      rw [hv, abs_le]; push_cast
      have : (e j : ℤ) ≤ 4 := by exact_mod_cast he4
      have : (4:ℤ) ≤ lim.word := by omega
      constructor <;> omega
    · have hv := hld.2.1.trans hD.1
      simp only [Expr.val, Op.eval] at hv ⊢
      rw [hv]; push_cast; rfl
    · simp only [setLocal]
      have hg := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        ((D+1 : ℕ) : ℤ), u, lc, ly, sgn, y14, (1 : ℕ)], mem⟩) (r := r) (a := 8) (c := 2) (A := st+16*j)
        (by simp [frame]) (by omega) hsw (by simpa using tl 2 (by omega) (by omega))
      have hev : Expr.val ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        ((D+1 : ℕ) : ℤ), u, lc, ly, sgn, y14, (1 : ℕ)], mem⟩ (M (v 8 +' k 2)) = (e j : ℤ) := hg.2.1.trans t2
      have hrd : (dg + j : ℕ) < lim.space := by omega
      refine IEnds.ite ⟨by simp [Cond.Safe, Expr.Safe, frame], hg.1⟩ ⟨trivial, hg.2.2⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
      · intro h2
        simp only [Cond.Holds] at h2
        rw [hev] at h2
        have h2' : D+1 = e j := by simp [Expr.val, frame] at h2; exact_mod_cast h2
        refine IEnds.storeToThen (dg+j) 0 ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
        rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
        refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
        simp [wbD3Nd, h2']
      · intro h2
        simp only [Cond.Holds] at h2
        rw [hev] at h2
        have h2' : ¬ D+1 = e j := by
          intro h; apply h2; simp [Expr.val, frame]; exact_mod_cast h
        refine IEnds.storeToThen (dg+j) ((D+1 : ℕ) : ℤ) ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
        rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
        d0set (0 : ℤ)
        refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
        simp [wbD3Nd, h2']
  · intro h1
    have hc0 : c = 0 := by
      rcases hc with h | h
      · exact h
      · exfalso; apply h1; simp [Cond.Holds, Expr.val, frame, h]
    subst hc0
    refine IEnds.skip ⟨rfl, ?_, y9, by simp [wbD3Nc]⟩
    simp only [wbD3Nd]
    simp only [if_neg (by omega : ¬ (0 = 1))]
    rw [← hD.1]; simp
  · rintro σ' r' ⟨rfl, hm, z9, hl⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hl hm
    subst hl hm
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, z9, y14, ?_⟩
    simp [wbD3Fr]
end


theorem wbD3_tab_of_eq {mem mem' : ℕ → ℤ} {r : Set ℤ} {st n dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (hdg : st+16*n ≤ dg)
    (h : ∀ z, z < dg → mem' z = mem z) : WBD3Tab mem' r st n e cm ym sg := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
  refine ⟨?_, ?_, ?_, ?_, f, g, h'⟩
  · rw [h _ (by omega)]; exact a
  · rw [h _ (by omega)]; exact b
  · rw [h _ (by omega)]; exact c
  · rw [h _ (by omega)]; exact d

theorem wbD3_tab_mono {mem : ℕ → ℤ} {r r' : Set ℤ} {st n : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (h : r ⊆ r') : WBD3Tab mem r' st n e cm ym sg := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
  exact ⟨a, b, c, d, fun i hi hi2 => h (f i hi hi2), g, h'⟩

theorem wbD3_cin_le (e : ℕ → ℕ) (u p : ℕ) : wbD3Cin e u p = 0 ∨ wbD3Cin e u p = 1 := by
  unfold wbD3Cin; split <;> simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_carry_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 lc ly sgn x14 : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Carry)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 st x9 u lc ly sgn x14 1), mem⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = mem z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig e (u+1) p) ∧
        ∃ y7 y9 y14 c : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 ((st+16*n : ℕ) : ℤ) y9 u lc ly sgn y14 c) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  refine IEnds.for (fun j σ' r' => (∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*j : ℕ) : ℤ) y9 u lc ly sgn y14 ((wbD3Cin e u j : ℕ) : ℤ))) ∧ r' = r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = mem z) ∧
        (∀ p < n, σ'.mem (dg+p) = if p < j then (wbDig e (u+1) p : ℤ) else (wbDig e u p : ℤ))) n 80 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x9, x14, ?_⟩, rfl, fun z _ => rfl, fun p hp => by simpa using (hD p hp).1⟩
    simp [wbD3Fr, wbD3_cin_zero, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hloc⟩, hr, hout, hdig⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hout hdig hc
    subst hloc hr
    simp [frame, wbD3Fr] at hc
    have hT' : WBD3Tab mem' r' st n e cm ym sg :=
      wbD3_tab_of_eq hT hdg (fun z hz => hout z (by omega))
    have hDj : mem' (dg+j) = (wbDig e u j : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r' := by
      refine ⟨?_, (hD j hj).2⟩
      have := hdig j hj
      simpa using this
    have hR := wbD3_carry_round (lim := lim) (P := P) (d := d) (N := N) (u := u) (lc := lc) (ly := ly)
      (sgn := sgn) (Y := Y) (b0 := b0) (stride := stride) (j := j) (c := wbD3Cin e u j)
      hT' hj hDj (wbD3_dig_lt e u j (hpos j hj)) (wbD3_cin_le e u j) hdg hsp hsw hw16 y9 y14
    subst hc
    have hodo := wbD3_odo (e := e) (u := u) (p := j) (fun q hq => hpos q (by omega)) (hpos j hj)
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z9, z14, hl2⟩
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), z9, z14, ?_⟩, rfl, ?_, ?_⟩
    · rw [hl2]; simp [wbD3Fr, frame]
    · show Function.update σ''.loc 7 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr, hodo.2]
    · intro z hz
      rw [hm2, Function.update_of_ne (by omega)]
      exact hout z hz
    · intro p hp
      rw [hm2]
      by_cases hpj : p = j
      · subst hpj
        simp [hodo.1]
      · rw [Function.update_of_ne (by omega), hdig p hp]
        have : (p < j+1) ↔ p < j := by omega
        simp [this]
  · intro σ' r' _ h
    obtain ⟨⟨y7, y9, y14, hl⟩, hr, hm, hdg'⟩ := h
    refine ⟨hr, hm, fun p hp => ?_, y7, y9, y14, _, hl⟩
    simpa [hp] using hdg' p hp
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: one outer round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbD3_tab_of_eq' {mem mem' : ℕ → ℤ} {r r' : Set ℤ} {st n dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (hdg : st+16*n ≤ dg) (hr : r ⊆ r')
    (h : ∀ z, st ≤ z → z < dg → mem' z = mem z) : WBD3Tab mem' r' st n e cm ym sg :=
  by
    refine wbD3_tab_mono ?_ hr
    intro p hp
    obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
    refine ⟨?_, ?_, ?_, ?_, f, g, h'⟩
    · rw [h _ (by omega) (by omega)]; exact a
    · rw [h _ (by omega) (by omega)]; exact b
    · rw [h _ (by omega) (by omega)]; exact c
    · rw [h _ (by omega) (by omega)]; exact d

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_body_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N y7 y8 y9 y11 y12 y13 y14 y15 : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hk : b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hY : ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word) :
    IEnds lim P d wbD3Body ⟨frame (wbD3Fr st n Y b0 stride dg N y7 y8 y9 u y11 y12 y13 y14 y15), mem⟩ r
      (250*n+150)
      fun σ' r' => r' = insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z =
          Function.update mem (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * mem (Y+wbLin n e ym u)) z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig e (u+1) p) ∧
        ∃ a7 a8 a9 a11 a12 a13 a14 a15 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N a7 a8 a9 u a11 a12 a13 a14 a15) := by
  have hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word := by
    have : wbLin n e cm u ≤ stride*wbLin n e cm u := Nat.le_mul_of_pos_left _ hs1
    have : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbLin n e cm u ≤ lim.space by omega)
    omega
  have hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbLin n e ym u ≤ lim.space by omega)
    omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD3Body wbD3Fr
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (100*n+20) (wbD3_acc_iends (lim := lim) (P := P) (d := d) (N := N) (x7 := y7) (x9 := y9)
    (x14 := y14) (car := y15) (Y := Y) (b0 := b0) (stride := stride) hT hD hdg hsp hsw hw16 hlc hly) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, a7, a9, a14, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame (wbD3Fr (st : ℤ) (n : ℤ) (Y : ℤ) (b0 : ℤ) (stride : ℤ) (dg : ℤ) N a7
      ((st+16*n : ℕ) : ℤ) a9 (u : ℤ) ((wbLin n e cm u : ℕ) : ℤ) ((wbLin n e ym u : ℕ) : ℤ) (wbSgnG n e sg u) a14 y15), m'⟩)
    (r := r') (a := 2) (b := 12) (A := Y) (B := wbLin n e ym u) (by simp [frame, wbD3Fr]) (by simp [frame, wbD3Fr])
    (by omega) hsw hY.1
  have hsgb : -1 ≤ wbSgnG n e sg u ∧ wbSgnG n e sg u ≤ 1 := by
    have := wbD3_sgn_abs e sg u n
    unfold wbD3SgnP at this
    unfold wbSgnG
    rcases this with h | h <;> rw [h] <;> omega
  have hkw : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ≤ lim.word := by
    have : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show b0+stride*wbLin n e cm u ≤ lim.space by omega)
    omega
  have hkv : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) = (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) := by push_cast; ring
  have hmul : |wbSgnG n e sg u * m' (Y+wbLin n e ym u)| ≤ lim.word := by
    rw [abs_mul]
    have : |wbSgnG n e sg u| ≤ 1 := by rw [abs_le]; omega
    calc _ ≤ 1 * |m' (Y+wbLin n e ym u)| := by gcongr
      _ ≤ _ := by linarith [hY.2.2.2]
  have hk0 : (0 : ℤ) ≤ (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) := by positivity
  have hkw' : (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) ≤ lim.word := by rw [← hkv]; exact hkw
  have hsm : (stride : ℤ) * (wbLin n e cm u : ℕ) ≤ lim.word := by
    have : (0:ℤ) ≤ b0 := by positivity
    omega
  have hsm0 : (0 : ℤ) ≤ (stride : ℤ) * (wbLin n e cm u : ℕ) := by positivity
  refine IEnds.storeToThen (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u))
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega⟩ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, wbD3Fr, abs_le]
    omega
  · simp [Expr.val, Op.eval, frame, wbD3Fr]
  · refine ⟨trivial, hl.1, ?_⟩
    have hv := hl.2.1
    simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]
    simp [frame, wbD3Fr]
    first | exact hmul | (rw [← abs_mul]; exact hmul)
  · show Op.mul.eval _ _ = _
    have hv := hl.2.1
    simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]
    simp [frame, wbD3Fr]
  · simp [OracleNativeExpressionReads]
  · simp only [OracleNativeExpressionReads]
    exact ⟨trivial, hl.2.2⟩
  · have hkst : ∀ z, st ≤ z → z < dg+n → (b0+stride*wbLin n e cm u) ≠ z := by intro z h1 h2 h3; omega
    simp only [wbD3Fr]
    d0set (1 : ℤ)
    d0set ((st : ℕ) : ℤ)
    have hT2 : WBD3Tab (Function.update m' (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u)))
        (insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r') st n e cm ym sg :=
      wbD3_tab_of_eq' hT hdg (Set.subset_insert _ _) (fun z h1 h2 => Function.update_of_ne (by omega) _ _)
    have hD2 : ∀ p < n, Function.update m' (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u)) (dg+p)
        = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r' := by
      intro p hp
      refine ⟨?_, Set.mem_insert_of_mem _ (hD p hp).2⟩
      rw [Function.update_of_ne (by omega)]
      exact (hD p hp).1
    refine (wbD3_carry_iends (lim := lim) (P := P) (d := d) (N := N) (x7 := a7) (x9 := a9)
      (lc := ((wbLin n e cm u : ℕ) : ℤ)) (ly := ((wbLin n e ym u : ℕ) : ℤ)) (sgn := wbSgnG n e sg u) (x14 := a14)
      (Y := Y) (b0 := b0) (stride := stride) hT2 hD2 hdg hsp hsw hw16).mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r'' ⟨rfl, hout, hdig, c7, c9, c14, cc, hl2⟩
    refine ⟨rfl, fun z hz => hout z hz, hdig, c7, ((st+16*n : ℕ) : ℤ), c9, ((wbLin n e cm u : ℕ) : ℤ),
      ((wbLin n e ym u : ℕ) : ℤ), wbSgnG n e sg u, c14, cc, ?_⟩
    rw [hl2]; simp [wbD3Fr]

end
end
end Frontier
end APSPResearch
end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Outer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the outer loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_outer_iends {mem μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ} (hT : WBD3Tab mem r0 st n e cm ym sg)
    (hmem : ∀ z, ¬ (dg ≤ z ∧ z < dg+n) → μ1 z = mem z)
    (hdig0 : ∀ p < n, μ1 (dg+p) = wbDig e 0 p ∧ ((dg+p : ℕ) : ℤ) ∈ r1) (hr01 : r0 ⊆ r1)
    (hk : ∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u')
    (hY : ∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r0 ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 10 (v 6) wbD3Body)
      ⟨frame (wbD3Fr st n Y b0 stride dg (wbPre e n : ℕ) a7 a8 a9 a10 a11 a12 a13 a14 a15), μ1⟩ r1
      (300*((wbPre e n+1)*(n+1)))
      fun σ' r' => r1 ⊆ r' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (b0+stride*wbLin n e cm u) = wbSgnG n e sg u * mem (Y+wbLin n e ym u) := by
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  have hkinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, b0+stride*wbLin n e cm u = b0+stride*wbLin n e cm u' → u = u' := by
    intro u hu u' hu' h
    exact hinj u hu u' hu' (Nat.eq_of_mul_eq_mul_left hs1 (by omega))
  refine IEnds.for (fun j σ' r' => (∃ c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e n : ℕ) c7 c8 c9 c10 c11 c12 c13 c14 c15)) ∧ r1 ⊆ r' ∧
      (∀ z, ((z < dg ∧ ∀ u' < j, z ≠ b0+stride*wbLin n e cm u') ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
      (∀ u' < j, ((b0+stride*wbLin n e cm u' : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (b0+stride*wbLin n e cm u') = wbSgnG n e sg u' * mem (Y+wbLin n e ym u')) ∧
      (∀ p < n, σ'.mem (dg+p) = wbDig e j p ∧ ((dg+p : ℕ) : ℤ) ∈ r')) (wbPre e n) (250*n+150) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨a7, a8, a9, 0, a11, a12, a13, a14, a15, ?_⟩, subset_rfl, ?_, fun u' hu' => absurd hu' (by omega), hdig0⟩
    · simp [wbD3Fr, update_frame_setLocal]
    · intro z hz
      apply hmem
      rcases hz with ⟨h1, -⟩ | h1 <;> omega
  · rintro j σ' r' hj hc ⟨⟨c7, c8, c9, c10, c11, c12, c13, c14, c15, hloc⟩, hr, hout, hkey, hdg'⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hloc hout hkey hdg' hc
    subst hloc
    simp [frame, wbD3Fr] at hc
    subst hc
    have hT' : WBD3Tab m' r' st n e cm ym sg :=
      wbD3_tab_of_eq' hT hdg (hr01.trans hr) (fun z h1 h2 => by
        rw [hout z (Or.inl ⟨h2, fun u' hu' => by have := hk u' (by omega); omega⟩)])
    obtain ⟨hY1, hY2, hY3, hY4⟩ := hY j hj
    have hYm : m' (Y+wbLin n e ym j) = mem (Y+wbLin n e ym j) := hout _ (Or.inr hY2)
    have hR := wbD3_body_iends (lim := lim) (P := P) (d := d) (N := ((wbPre e n : ℕ) : ℤ)) (u := j)
      (y7 := c7) (y8 := c8) (y9 := c9) (y11 := c11) (y12 := c12) (y13 := c13) (y14 := c14) (y15 := c15)
      hT' hdg' hdg hsp hsw hw16 (hk j hj) hs1 ⟨hr01.trans hr hY1, hY2, hY3, by rw [hYm]; exact hY4⟩
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hout2, hdig2, a7', a8', a9', a11', a12', a13', a14', a15', hl2⟩
    have hkj := hk j hj
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hl2]; simp [wbD3Fr, frame]
    · refine ⟨a7', a8', a9', ((j+1 : ℕ) : ℤ), a11', a12', a13', a14', a15', ?_⟩
      show Function.update _ 10 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr]
    · exact hr.trans (Set.subset_insert _ _)
    · intro z hz
      show σ''.mem z = mem z
      have hnr : ¬ (dg ≤ z ∧ z < dg+n) := by
        rcases hz with ⟨h1, -⟩ | h1 <;> omega
      have hzk : z ≠ b0+stride*wbLin n e cm j := by
        rcases hz with ⟨-, h2⟩ | h1
        · exact h2 j (by omega)
        · omega
      rw [hout2 z hnr, Function.update_of_ne hzk]
      apply hout z
      rcases hz with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨h1, fun u' hu' => h2 u' (by omega)⟩
      · exact Or.inr h1
    · intro u' hu'
      show ((b0+stride*wbLin n e cm u' : ℕ) : ℤ) ∈ insert _ r' ∧ σ''.mem _ = _
      have hnr : ¬ (dg ≤ b0+stride*wbLin n e cm u' ∧ b0+stride*wbLin n e cm u' < dg+n) := by
        have := hk u' (by omega); omega
      by_cases huj : u' = j
      · subst huj
        refine ⟨Set.mem_insert _ _, ?_⟩
        rw [hout2 _ hnr, Function.update_self, hYm]
      · have hne : b0+stride*wbLin n e cm u' ≠ b0+stride*wbLin n e cm j := fun h =>
          huj (hkinj u' (by omega) j (by omega) h)
        refine ⟨Set.mem_insert_of_mem _ (hkey u' (by omega)).1, ?_⟩
        rw [hout2 _ hnr, Function.update_of_ne hne]
        exact (hkey u' (by omega)).2
    · intro p hp
      exact ⟨hdig2 p hp, Set.mem_insert_of_mem _ (hdg' p hp).2⟩
  · rintro σ' r' hc ⟨-, hr, hout, hkey, hdg'⟩
    refine ⟨hr, fun z hz => hout z ?_, fun u hu => hkey u hu⟩
    rcases hz with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro j σ' r' hj hc ⟨⟨c7, c8, c9, c10, c11, c12, c13, c14, c15, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_main_iends {mem : ℕ → ℤ} {r0 : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r0 st n e cm ym sg)
    (hk : ∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u')
    (hY : ∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r0 ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD3Main ⟨frame (wbD3Fr st n Y b0 stride dg 0 0 0 0 0 0 0 0 0 0), mem⟩ r0
      (400*((wbPre e n+1)*(n+1)))
      fun σ' r' => r0 ⊆ r' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (b0+stride*wbLin n e cm u) = wbSgnG n e sg u * mem (Y+wbLin n e ym u) := by
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  have hkinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, b0+stride*wbLin n e cm u = b0+stride*wbLin n e cm u' → u = u' := by
    intro u hu u' hu' h
    exact hinj u hu u' hu' (Nat.eq_of_mul_eq_mul_left hs1 (by omega))
  have hNst : wbPre e n ≤ st := wbD3_card_le (fun u => b0+stride*wbLin n e cm u) hk hkinj
  have hNp : 0 < wbPre e n := wbD3_pre_pos e hpos
  have hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre e n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre e n ≤ lim.space by omega)
    omega
  have hcost : 80*n+60 ≤ 100*((wbPre e n+1)*(n+1)) := by nlinarith
  have hcost2 : 400*((wbPre e n+1)*(n+1)) = 100*((wbPre e n+1)*(n+1)) + 300*((wbPre e n+1)*(n+1)) := by ring
  unfold wbD3Main wbD3Fr
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (40*n+20) (wbD3_prod_iends (lim := lim) (P := P) (d := d) (st := st) (n := n) (Y := Y) (b0 := b0)
    (stride := stride) (dg := dg) (x7 := 0) (x9 := 0) (u := 0) (lc := 0) (ly := 0) (sgn := 0) (x14 := 0) (car := 0)
    hT hdg hsp hsw hNw hw16) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y7, y14, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  simp only [wbD3Fr]
  refine IEnds.seq (40*n+20) (wbD3_zero_iends (lim := lim) (P := P) (d := d) hsp hsw hw16) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r1 ⟨⟨z7, hl⟩, hW⟩
  obtain ⟨loc, μ1⟩ := σ'
  simp only at hl hW
  subst hl
  obtain ⟨w1, w2, w3, w4⟩ := hW
  refine (wbD3_outer_iends (lim := lim) (P := P) (d := d) (mem := m') (μ1 := μ1) (r0 := r') (r1 := r1) hT
    (fun z hz => w1 z (by omega)) (fun p hp => ⟨by simpa [wbDig] using w2 p hp, by simpa using w4 p hp⟩) w3 hk hs1 hinj hY
    hdg hsp hsw hw16 hNw).mono ?_ ?_
  · simp [Expr.cost]; omega
  · rintro σ'' r'' ⟨h1, h2, h3⟩
    exact ⟨w3.trans h1, h2, h3⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the code

Registers: `0 st, 1 n, 2 k, 3 W, 4 t, 5 rem, 6 cap, 7 off, 8 rl, 9 rbase, 10 mul, 11 dg, 12 out,
13 N, 14 j, 15 p, 16 sp, 17 ls, 18 tot, 19 bad, 20 s, 21 jj, 22 qq, 23 cnt, 24 tmp, 25 tmp2, 26 ptr`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

def wbD1Lsum : Stmt :=
  .set 24 (M (v 16 +' k 3)) ;; .set 25 (M (v 11 +' v 15)) ;; .set 24 (v 24 +' v 25) ;;
  .set 25 (M (v 16 +' k 4)) ;; .set 24 (v 24 *' v 25) ;; .set 24 (v 24 *' v 10) ;;
  .set 17 (v 17 +' v 24) ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Tot : Stmt :=
  .set 24 (M (v 16 +' k 3)) ;; .set 25 (M (v 26 +' k 0)) ;; .set 24 (v 24 +' v 25) ;;
  .ite (v 24 =' v 8) (.set 18 (v 18 +' k 1) ;; .skip) .skip ;;
  .set 16 (v 16 +' k 16) ;; .set 26 (v 26 +' k 1) ;; .skip

def wbD1Inner : Stmt :=
  .set 25 (v 22 +' v 7) ;; .set 24 (v 25 *' k 16) ;; .set 24 (v 24 +' v 0) ;;
  .set 24 (M (v 24 +' k 3)) ;; .set 25 (M (v 11 +' v 25)) ;; .set 24 (v 24 +' v 25) ;;
  .ite (v 24 =' v 8) (.set 23 (v 23 +' k 1) ;; .skip) .skip ;;
  .set 22 (v 22 +' k 1) ;;
  .ite (v 22 =' v 2) (.set 22 (k 0) ;; .skip) .skip ;; .skip

def wbD1Win : Stmt :=
  .set 23 (k 0) ;; .set 22 (v 20) ;; Stmt.for 21 (v 3) wbD1Inner ;;
  .ite (v 20 <' v 4)
    (.ite (v 6 <' v 23) .skip (.set 19 (k 1) ;; .skip))
    (.ite (v 6 <' v 23) (.set 19 (k 1) ;; .skip) .skip) ;; .skip

def wbD1Zero : Stmt := .store (v 11 +' v 15) (k 0) ;; .skip

def wbD1Prod : Stmt :=
  .set 24 (M (v 16 +' k 0)) ;; .set 13 (v 13 *' v 24) ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Carry : Stmt :=
  .ite (v 18 =' k 1)
    (.set 24 (M (v 11 +' v 15)) ;; .set 24 (v 24 +' k 1) ;; .set 25 (M (v 16 +' k 0)) ;;
     .ite (v 24 =' v 25) (.store (v 11 +' v 15) (k 0) ;; .skip)
       (.store (v 11 +' v 15) (v 24) ;; .set 18 (k 0) ;; .skip))
    .skip ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Body : Stmt :=
  .set 17 (k 0) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Lsum ;;
  .set 18 (k 0) ;; .set 16 (v 7 *' k 16) ;; .set 16 (v 16 +' v 0) ;; .set 26 (v 11 +' v 7) ;;
  Stmt.for 15 (v 2) wbD1Tot ;;
  .ite (v 5 <' v 18) (.set 19 (k 1) ;; .skip) (.set 19 (k 0) ;; .skip) ;;
  Stmt.for 20 (v 4 +' k 1) wbD1Win ;;
  .ite (v 19 =' k 0) (.set 24 (M (v 9 +' v 17)) ;; .store (v 12 +' v 14) (v 24) ;; .skip)
    (.store (v 12 +' v 14) (k 0) ;; .skip) ;;
  .set 18 (k 1) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Carry

def wbD1Main : Stmt :=
  .set 13 (k 1) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Prod ;;
  Stmt.for 15 (v 1) wbD1Zero ;;
  Stmt.for 14 (v 13) wbD1Body

def wbD1Lib (_ : ℕ) : Program := [wbD1Main]

/-- The register list. -/
def wbD1Fr (st n k W t rem cap off rl rbase mul dg out N j p sp ls tot bad s jj qq cnt tmp tmp2 ptr : ℤ) :
    List ℤ :=
  [st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out, N, j, p, sp, ls, tot, bad, s, jj, qq, cnt, tmp, tmp2, ptr]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Lsum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the letter-sum loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The site table facts used by the fill. -/
def WBD1Tab (μ : ℕ → ℤ) (r : Set ℤ) (st n : ℕ) (rr lo ω : ℕ → ℕ) : Prop :=
  ∀ p < n, μ (st+16*p) = rr p ∧ μ (st+16*p+3) = lo p ∧ μ (st+16*p+4) = ω p ∧
    ((st+16*p : ℕ) : ℤ) ∈ r ∧ ((st+16*p+3 : ℕ) : ℤ) ∈ r ∧ ((st+16*p+4 : ℕ) : ℤ) ∈ r ∧
    1 ≤ rr p ∧ rr p ≤ 4 ∧ lo p ≤ 4

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_lsum_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx tot bad s jj qq cnt a24 a25 ptr : ℤ} {j i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hmul : 1 ≤ mul)
    (hb : rbase + wbLsum n rr lo ω j * mul < dg) :
    IEnds lim P d wbD1Lsum ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx i
        ((st+16*i : ℕ) : ℤ) (wbD1Ps rr lo ω mul j i : ℕ) tot bad s jj qq cnt a24 a25 ptr), μ⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx i ((st+16*(i+1) : ℕ) : ℤ) (wbD1Ps rr lo ω mul j (i+1) : ℕ) tot bad s jj qq cnt b24 b25 ptr) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT i hi
  obtain ⟨d1, d2⟩ := hD i hi
  have hps := wbD1_ps_succ rr lo ω mul j i
  have hpsn : wbD1Ps rr lo ω mul j (i+1) ≤ wbLsum n rr lo ω j * mul := by
    rw [← wbD1_ps_eq n]; exact wbD1_ps_le rr lo ω mul j hi
  have hdgl : wbDig rr j i < rr i := wbD3_dig_lt rr j i hr1
  have hspw : ((st+16*i+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*i+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*i+16 ≤ lim.space by omega)
    omega
  have hP : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show _ ≤ lim.space by omega)
    omega
  have h5 : (lo i+wbDig rr j i)*ω i ≤ (lo i+wbDig rr j i)*ω i*mul := Nat.le_mul_of_pos_right _ (by omega)
  have h8 : ((lo i+wbDig rr j i : ℕ) : ℤ) ≤ lim.word := by
    have h1 : lo i+wbDig rr j i ≤ 8 := by omega
    have h2 : ((lo i+wbDig rr j i : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    omega
  have hz5 : (((lo i+wbDig rr j i)*ω i : ℕ) : ℤ) ≤ lim.word := by
    have : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) := by
      exact_mod_cast (show (lo i+wbDig rr j i)*ω i*mul ≤ _ by omega)
    have : (((lo i+wbDig rr j i)*ω i : ℕ) : ℤ) ≤ (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) := by exact_mod_cast h5
    omega
  have hz6 : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ lim.word := by
    have : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) := by
      exact_mod_cast (show (lo i+wbDig rr j i)*ω i*mul ≤ _ by omega)
    omega
  have hz6' : (((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ)) ≤ lim.word := by
    have : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) = ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) := by
      rw [hps]; push_cast; ring
    omega
  unfold wbD1Lsum wbD1Fr
  refine IEnds.d3ldThen (A := st+16*i) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ld2Then (A := dg) (B := i) (x := 25) _ (by simp) (by simp) (by omega) hsw d2 d1 (by norm_num) ?_
  simp only [setLocal]
  have p1 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) ≤ lim.word := by push_cast at h8; exact h8
  have p2 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) ≤ lim.word := by push_cast at hz5; exact hz5
  have p3 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) ≤ lim.word := by push_cast at hz6; exact hz6
  have p4 : ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) ≤ lim.word := by
    push_cast at hz6'; exact hz6'
  have q1 : (0:ℤ) ≤ ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) := by positivity
  have q2 : (0:ℤ) ≤ ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) := by positivity
  have p5 : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) = ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) +
      ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) := by rw [hps]; push_cast; ring
  d0set (((lo i+wbDig rr j i : ℕ)) : ℤ)
  refine IEnds.d3ldThen (A := st+16*i) (x := 25) (c := 4) _ (by simp) (by omega) hsw l4 t4 (by norm_num) ?_
  simp only [setLocal]
  d0set ((((lo i+wbDig rr j i)*ω i : ℕ)) : ℤ)
  d0set ((((lo i+wbDig rr j i)*ω i*mul : ℕ)) : ℤ)
  d0set (((wbD1Ps rr lo ω mul j (i+1) : ℕ)) : ℤ)
  d0set (((st+16*(i+1) : ℕ)) : ℤ)
  refine IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_lsum_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp tot bad s jj qq cnt a24 a25 ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hmul : 1 ≤ mul) (hb : rbase + wbLsum n rr lo ω j * mul < dg) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Lsum) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        st 0 tot bad s jj qq cnt a24 a25 ptr), μ⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*n : ℕ) : ℤ) (wbLsum n rr lo ω j * mul : ℕ) tot bad s jj qq cnt b24 b25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*i : ℕ) : ℤ) (wbD1Ps rr lo ω mul j i : ℕ) tot bad s jj qq cnt b24 b25 ptr)) ∧
        r' = r ∧ σ'.mem = μ) n 80 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1Ps, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_lsum_round (lim := lim) (P := P) (d := d) hT hD hi hdg hsp hsw hw16 hmul hb).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm⟩ := h
    refine ⟨hr, hm, y15, b24, b25, ?_⟩
    rw [hl, wbD1_ps_eq]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Tot` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the rare total loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The rare indicator of axis position `q`. -/
def wbD1Rho (rr lo : ℕ → ℕ) (j off rl : ℕ) (q : ℕ) : Bool :=
  decide (lo (q+off)+wbDig rr j (q+off) = rl)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_tot_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad s jj qq cnt a24 a25 : ℤ} {j i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < k) (hok : off+k ≤ n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Tot ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) bad s jj qq cnt a24 a25
        ((dg+(i+off) : ℕ) : ℤ)), μ⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 ((st+16*(i+1+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ)
        bad s jj qq cnt b24 b25 ((dg+(i+1+off) : ℕ) : ℤ)) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT (i+off) (by omega)
  obtain ⟨d1, d2⟩ := hD (i+off) (by omega)
  have hdl : wbDig rr j (i+off) < rr (i+off) := wbD3_dig_lt rr j (i+off) hr1
  have hspw : ((st+16*(i+1+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*(i+1+off) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*(i+1+off) ≤ lim.space by omega)
    omega
  have hdw : ((dg+(i+1+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg+(i+1+off) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+(i+1+off) ≤ lim.space by omega)
    omega
  have hts : wbD1TotN (wbD1Rho rr lo j off rl) i + 1 ≤ k := by
    unfold wbD1TotN
    calc _ ≤ ∑ q ∈ range i, 1 + 1 := by
          have := Finset.sum_le_sum (s := range i) (f := fun q => if wbD1Rho rr lo j off rl q then 1 else 0) (g := fun _ => 1)
            (fun _ _ => by split <;> simp)
          omega
      _ ≤ k := by simp; omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have htw : ((wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((wbD1TotN (wbD1Rho rr lo j off rl) i + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast hts
    push_cast at this; omega
  have h8 : ((lo (i+off) : ℤ) + (wbDig rr j (i+off) : ℤ)) ≤ lim.word := by
    have h1 : lo (i+off) + wbDig rr j (i+off) ≤ 8 := by omega
    have h2 : ((lo (i+off) + wbDig rr j (i+off) : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    push_cast at h2; omega
  unfold wbD1Tot wbD1Fr
  refine IEnds.d3ldThen (A := st+16*(i+off)) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ldThen (A := dg+(i+off)) (x := 25) (c := 0) _ (by simp) (by omega) hsw
    (by simpa using d2) (by simpa using d1) (by norm_num) ?_
  simp only [setLocal]
  d0set (((lo (i+off)+wbDig rr j (i+off) : ℕ)) : ℤ)
  have hsuc := wbD1_tot_succ (wbD1Rho rr lo j off rl) i
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ) bad s jj qq cnt
      ((lo (i+off)+wbDig rr j (i+off) : ℕ) : ℤ) ((wbDig rr j (i+off) : ℕ) : ℤ)
      ((dg+(i+off) : ℕ) : ℤ)), μ⟩ ∧ r' = r)
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hρ : wbD1Rho rr lo j off rl i = true := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; exact_mod_cast h1
    have e1 : ((wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ) : ℤ) = ((wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) : ℤ) + 1 := by
      rw [hsuc, hρ]; push_cast; simp
    d0set (((wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hρ : wbD1Rho rr lo j off rl i = false := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; intro h; apply h1; exact_mod_cast h
    have e1 : wbD1TotN (wbD1Rho rr lo j off rl) (i+1) = wbD1TotN (wbD1Rho rr lo j off rl) i := by
      rw [hsuc, hρ]; simp
    rw [e1]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    simp only [wbD1Fr]
    d0set (((st+16*(i+1+off) : ℕ)) : ℤ)
    d0set (((dg+(i+1+off) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_tot_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad s jj qq cnt a24 a25 sp ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hok : off+k ≤ n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 2) wbD1Tot) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        ((st+16*off : ℕ) : ℤ) ls 0 bad s jj qq cnt a24 a25 ((dg+off : ℕ) : ℤ)), μ⟩ r (100*k+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 b25 sp' ptr' : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 sp' ls (wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) bad s jj qq cnt b24 b25 ptr') := by
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) bad s jj qq cnt
        b24 b25 ((dg+(i+off) : ℕ) : ℤ))) ∧ r' = r ∧ σ'.mem = μ) k 80 ?_ ?_ ?_ ?_ hk (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1TotN, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_tot_round (lim := lim) (P := P) (d := d) hT hD hi hok hdg hsp hsw hw16 hrl hk).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y15, b24, b25, _, _, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Win` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the window count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_inner_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 a24 a25 ptr : ℤ} {j s0 i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < W) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Inner ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15 sp ls tot bad
        (s0 : ℕ) x21 (((s0+i) % k : ℕ) : ℤ) (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) a24 a25 ptr), μ⟩ r 120
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) x21 (((s0+(i+1)) % k : ℕ) : ℤ)
        (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) b24 b25 ptr) := by
  have hqlt0 : (s0+i) % k < k := Nat.mod_lt _ (by omega)
  generalize hqv : (s0+i) % k = qv at hqlt0 ⊢
  have hqlt : qv < k := hqlt0
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT (qv + off) (by omega)
  obtain ⟨d1, d2⟩ := hD (qv + off) (by omega)
  have hdl : wbDig rr j (qv + off) < rr (qv + off) := wbD3_dig_lt rr j _ hr1
  have hcn : wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i ≤ i := by
    unfold wbD1Cnt
    calc _ ≤ ∑ q ∈ range i, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
      _ = i := by simp
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hcw : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast (by omega)
    push_cast at this; omega
  have hkw1 : (k : ℤ) + 1 ≤ lim.word ∨ True := Or.inr trivial
  have hspw : ((st+16*(qv+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*(qv+off) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show st+16*(qv+off) ≤ lim.space by omega)
    omega
  have h16w : (16 * (qv + off) : ℤ) ≤ lim.word := by
    have : ((16*(qv+off) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show 16*(qv+off) ≤ lim.space by omega)
    push_cast at this; omega
  have hqk : ((qv : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((qv + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast hqlt
    push_cast at this; omega
  have h8 : ((lo (qv+off) : ℤ) + (wbDig rr j (qv+off) : ℤ)) ≤ lim.word := by
    have h1 : lo (qv+off) + wbDig rr j (qv+off) ≤ 8 := by omega
    have h2 : ((lo (qv+off) + wbDig rr j (qv+off) : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    push_cast at h2; omega
  have hqo : ((qv : ℕ) : ℤ) + (off : ℤ) ≤ lim.word := by
    have : (((qv+off : ℕ)) : ℤ) ≤ lim.space := by
      exact_mod_cast (show qv+off ≤ lim.space by omega)
    push_cast at this; omega
  unfold wbD1Inner wbD1Fr
  d0set (((qv + off : ℕ)) : ℤ)
  d0set (((16*(qv + off) : ℕ)) : ℤ)
  d0set (((st+16*(qv + off) : ℕ)) : ℤ)
  refine IEnds.d3ldThen (A := st+16*(qv+off)) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ld2Then (A := dg) (B := qv+off) (x := 25) _ (by simp) (by simp) (by omega) hsw
    (by simpa using d2) d1 (by norm_num) ?_
  simp only [setLocal]
  d0set (((lo (qv+off)+wbDig rr j (qv+off) : ℕ)) : ℤ)
  have hsuc := wbD1_cnt_succ k (wbD1Rho rr lo j off rl) s0 i
  rw [hqv] at hsuc
  have hwrap := wbD1_wrap (k := k) (s := s0) (jj := i) (qq := qv) (by omega) hqv.symm
  have hsi : s0+(i+1) = s0+i+1 := by omega
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      sp ls tot bad (s0 : ℕ) x21 (qv : ℕ)
      (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) ((lo (qv+off)+wbDig rr j (qv+off) : ℕ) : ℤ)
      ((wbDig rr j (qv+off) : ℕ) : ℤ) ptr), μ⟩ ∧ r' = r)
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hρ : wbD1Rho rr lo j off rl qv = true := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; exact_mod_cast h1
    have e1 : ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) : ℤ) =
        ((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) : ℤ) + 1 := by
      rw [hsuc, hρ]; push_cast; simp
    d0set (((wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hρ : wbD1Rho rr lo j off rl qv = false := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; intro h; apply h1; exact_mod_cast h
    have e1 : wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) = wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i := by
      rw [hsuc, hρ]; simp
    rw [e1]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    simp only [wbD1Fr]
    d0set (((qv+1 : ℕ)) : ℤ)
    refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r'' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      sp ls tot bad (s0 : ℕ) x21 (((s0+(i+1)) % k : ℕ) : ℤ)
      (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 (i+1) : ℕ) ((lo (qv+off)+wbDig rr j (qv+off) : ℕ) : ℤ)
      ((wbDig rr j (qv+off) : ℕ) : ℤ) ptr), μ⟩ ∧ r'' = r')
      (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
    · intro h1
      have hq : qv+1 = k := by simp [Cond.Holds, Expr.val, frame] at h1; exact_mod_cast h1
      have hw0 : (s0+(i+1)) % k = 0 := by rw [hsi, ← hwrap]; simp [hq]
      d0set (0 : ℤ)
      rw [hw0]
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h1
      have hq : ¬ qv+1 = k := by
        intro h; apply h1; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
      have hw0 : (s0+(i+1)) % k = qv+1 := by rw [hsi, ← hwrap]; simp [hq]
      rw [hw0]
      exact IEnds.skip ⟨rfl, rfl⟩
    · rintro σ'' r'' ⟨rfl, rfl⟩
      exact IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_inner_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 cn a24 a25 ptr : ℤ} {j s0 : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hs0 : s0 < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 21 (v 3) wbD1Inner) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad (s0 : ℕ) x21 (s0 : ℕ) 0 a24 a25 ptr), μ⟩ r (130*W+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y21 q b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) y21 q (wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) b24 b25 ptr) := by
  have hWw : (W : ℤ) ≤ lim.word := by have : (W : ℤ) ≤ k := by exact_mod_cast hWk
                                      omega
  refine IEnds.for (fun i σ' r' => (∃ y21 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot bad (s0 : ℕ) y21 (((s0+i) % k : ℕ) : ℤ)
        (wbD1Cnt k (wbD1Rho rr lo j off rl) s0 i : ℕ) b24 b25 ptr)) ∧ r' = r ∧ σ'.mem = μ) W 120 ?_ ?_ ?_ ?_ hWw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1Cnt, update_frame_setLocal, Nat.mod_eq_of_lt hs0]
  · rintro i σ' r' hi hc ⟨⟨y21, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_inner_round (lim := lim) (P := P) (d := d) hT hD hi hWk hk1 hok hdg hsp hsw hw16 hrl hk).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 21 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y21, b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y21, _, b24, b25, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y21, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

/-- The window violation step on the flag. -/
def wbD1BadStep (t cap s0 c : ℕ) (bad : ℤ) : ℤ :=
  if (s0 < t ∧ c ≤ cap) ∨ (¬ s0 < t ∧ cap < c) then 1 else bad

set_option maxHeartbeats 8000000 in
theorem wbD1_win_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot bad x21 q cn a24 a25 ptr : ℤ} {j s0 : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (hs0 : s0 < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Win ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad (s0 : ℕ) x21 q cn a24 a25 ptr), μ⟩ r (130*W+80)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot (wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad) (s0 : ℕ)
        y21 q' c' b24 b25 ptr) := by
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD1Win wbD1Fr
  d0set (0 : ℤ)
  d0set ((s0 : ℕ) : ℤ)
  refine IEnds.seq (130*W+20) (wbD1_inner_iends (lim := lim) (P := P) (d := d) (cn := 0) hT hD hWk hk1 hs0 hok hdg hsp hsw hw16 hrl hk) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ' r' ⟨rfl, hm, y21, q', b24, b25, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = μ at hm
  subst hl hm
  have hcw : ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ) ≤ lim.word := by
    have : wbWinCnt k W (wbD1Rho rr lo j off rl) s0 ≤ W := by
      unfold wbWinCnt
      calc _ ≤ ∑ q ∈ range W, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
        _ = W := by simp
    have h2 : ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ) ≤ k := by exact_mod_cast (by omega)
    omega
  refine IEnds.d0iteThen (T₁ := 40) (Q₁ := fun σ' r2 => σ' = ⟨frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out,
      N, jx, x15, sp, ls, tot, wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad, (s0 : ℕ), y21, q',
      ((wbWinCnt k W (wbD1Rho rr lo j off rl) s0 : ℕ) : ℤ), b24, b25, ptr], m'⟩ ∧ r2 = r')
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hlt : s0 < t := by simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h1; exact_mod_cast h1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, wbD1Fr]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h2; exact_mod_cast h2
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = bad := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      have h2' : ¬ cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = 1 := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      simp only [wbD1Fr]
      d0set (1 : ℤ)
      exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hlt : ¬ s0 < t := by
      intro h; apply h1; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, wbD1Fr]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        simp [Cond.Holds, Expr.val, frame, wbD1Fr] at h2; exact_mod_cast h2
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = 1 := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      simp only [wbD1Fr]
      d0set (1 : ℤ)
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      have h2' : ¬ cap < wbWinCnt k W (wbD1Rho rr lo j off rl) s0 := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame, wbD1Fr]; exact_mod_cast h
      have : wbD1BadStep t cap s0 (wbWinCnt k W (wbD1Rho rr lo j off rl) s0) bad = bad := by
        simp [wbD1BadStep, hlt]; omega
      rw [this]
      exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r'' ⟨hs, hr⟩
    subst hs
    exact IEnds.skip ⟨hr, rfl, _, _, _, _, _, rfl⟩

end

/-- The flag after the starts `< i`. -/
def wbD1BadSeq (cnt : ℕ → ℕ) (t cap : ℕ) (bad0 : ℤ) : ℕ → ℤ
  | 0 => bad0
  | i+1 => wbD1BadStep t cap i (cnt i) (wbD1BadSeq cnt t cap bad0 i)

theorem wbD1_badseq_01 (cnt : ℕ → ℕ) (t cap : ℕ) {bad0 : ℤ} (h : bad0 = 0 ∨ bad0 = 1) (i : ℕ) :
    wbD1BadSeq cnt t cap bad0 i = 0 ∨ wbD1BadSeq cnt t cap bad0 i = 1 := by
  induction i with
  | zero => exact h
  | succ i ih => unfold wbD1BadSeq wbD1BadStep; split <;> simp_all

theorem wbD1_badseq_iff (k t cap : ℕ) (cnt : ℕ → ℕ) {bad0 : ℤ} (h : bad0 = 0 ∨ bad0 = 1) (i : ℕ) :
    wbD1BadSeq cnt t cap bad0 i = 0 ↔ bad0 = 0 ∧ ¬ wbD1Viol k t cap cnt i := by
  induction i with
  | zero => simp [wbD1BadSeq, wbD1Viol]
  | succ i ih =>
    rw [wbD1_viol_succ]
    unfold wbD1BadSeq wbD1BadStep
    split
    · rename_i hc
      constructor
      · intro h; norm_num at h
      · rintro ⟨-, h⟩; exact absurd (Or.inr hc) h
    · rename_i hc
      rw [ih]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rintro (hv | hv)
        · exact h1 hv
        · exact hc hv
      · rintro ⟨h0, h1⟩
        exact ⟨h0, fun hv => h1 (Or.inl hv)⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_win_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp ls tot x20 x21 q cn a24 a25 ptr : ℤ} {j : ℕ} {bad0 : ℤ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hWk : W ≤ k) (hk1 : 1 ≤ k)
    (ht : t < k) (hok : off+k ≤ n) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 20 (v 4 +' Light.k 1) wbD1Win) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad0 x20 x21 q cn a24 a25 ptr), μ⟩ r (150*((t+1)*(W+1))+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y20 y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot
        (wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap bad0 (t+1))
        y20 y21 q' c' b24 b25 ptr) := by
  have htw : ((t+1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((t+1 : ℕ) : ℤ) ≤ k := by exact_mod_cast ht
    omega
  refine IEnds.for (fun i σ' r' => (∃ y20 y21 q' c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 sp ls tot
        (wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap bad0 i)
        y20 y21 q' c' b24 b25 ptr)) ∧ r' = r ∧ σ'.mem = μ) (t+1) (130*W+80) ?_ ?_ ?_ ?_ htw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨0, x21, q, cn, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1BadSeq, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y20, y21, q', c', b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_win_round (lim := lim) (P := P) (d := d) (s0 := i) hT hD hWk hk1 (by omega) hok hdg hsp hsw hw16 hrl hk).mono (by omega) ?_
    rintro σ'' r'' ⟨rfl, hm2, z20, z21, z22, z23, z24, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z20, z21, z22, z23, z24, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 20 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr, wbD1BadSeq]
  · intro σ' r' _ h
    obtain ⟨⟨y20, y21, q', c', b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y20, y21, q', c', b24, b25, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y20, y21, q', c', b24, b25, hl⟩, -, -⟩
    have htw' : (t : ℤ) + 1 ≤ lim.word := by push_cast at htw; exact htw
    have hz1 : (1 : ℤ) ≤ lim.word := by omega
    refine ⟨?_, ?_, by simp [OracleNativeExpressionReads]⟩
    · simp [Expr.Safe, hl, wbD1Fr, frame, abs_le]
      omega
    · simp [Expr.val, hl, wbD1Fr, frame]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Init` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the size and the digit reset
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_prod_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {jx x15 ls tot bad x20 x21 q cn a24 a25 ptr x16 : ℤ}
    (hT : WBD1Tab μ r st n rr lo ω) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Prod) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out 1 jx x15
        st ls tot bad x20 x21 q cn a24 a25 ptr), μ⟩ r (40*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        (wbPre rr n : ℕ) jx y15 ((st+16*n : ℕ) : ℤ) ls tot bad x20 x21 q cn b24 a25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  refine IEnds.for (fun j σ' r' => (∃ y15 b24 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        (wbPre rr j : ℕ) jx y15 ((st+16*j : ℕ) : ℤ) ls tot bad x20 x21 q cn b24 a25 ptr)) ∧ r' = r ∧ σ'.mem = μ)
      n 13 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbPre, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y15, b24, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT j hj
    have hN1 : wbPre rr (j+1) ≤ wbPre rr n := wbD3_pre_mono rr hpos (by omega)
    have hN4 : (wbPre rr (j+1) : ℤ) = (wbPre rr j : ℤ) * (rr j : ℤ) := by rw [wbD0_pre_succ]; push_cast; ring
    have hN2 : (wbPre rr j : ℤ) * (rr j : ℤ) ≤ lim.word := by
      have : ((wbPre rr (j+1) : ℕ) : ℤ) ≤ ((wbPre rr n : ℕ) : ℤ) := by exact_mod_cast hN1
      omega
    have hN3 : 0 ≤ (wbPre rr j : ℤ) * (rr j : ℤ) := by positivity
    have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
      omega
    unfold wbD1Prod wbD1Fr
    refine IEnds.d3ldThen (A := st+16*j) (x := 24) (c := 0) _ (by simp) (by omega) hsw (by simpa using l0) (by simpa using t0) (by norm_num) ?_
    simp only [setLocal]
    d0set (((wbPre rr (j+1) : ℕ)) : ℤ)
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨?_, ⟨((j+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), ?_⟩, rfl, rfl⟩
    · simpa using hc
    · show Function.update _ 15 _ = _
      rw [update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y15, b24, hl⟩
  · rintro j σ' r' hj hc ⟨⟨y15, b24, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {N jx x15 sp ls tot bad x20 x21 q cn a24 a25 ptr : ℤ} (hsp : dg+n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Zero) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        sp ls tot bad x20 x21 q cn a24 a25 ptr), μ⟩ r (40*n+20)
      fun σ' r' => (∃ y15 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
        sp ls tot bad x20 x21 q cn a24 a25 ptr)) ∧ WrR dg (fun _ => 0) 0 n μ σ'.mem r r' := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y15 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
        sp ls tot bad x20 x21 q cn a24 a25 ptr)) ∧ WrR dg (fun _ => 0) 0 j μ σ'.mem r r') n 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbD1Fr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y15, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbD1Fr] at hc
    subst hc
    unfold wbD1Zero wbD1Fr
    have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
      omega
    d0store (dg+j) (0 : ℤ)
    refine IEnds.skip ⟨rfl, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 15 _ = _
      rw [update_frame_setLocal]
      simp [wbD1Fr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y15, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Carry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the odometer step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_carry_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx ls bad x20 x21 q cn ptr : ℤ} {j c D : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω) (hj : j < n)
    (hD : μ (dg+j) = (D : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r) (hDl : D < rr j) (hc : c = 0 ∨ c = 1)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (a24 a25 : ℤ) :
    IEnds lim P d wbD1Carry ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx j
        ((st+16*j : ℕ) : ℤ) ls c bad x20 x21 q cn a24 a25 ptr), μ⟩ r 120
      fun σ' r' => r' = r ∧ σ'.mem = Function.update μ (dg+j) (wbD3Nd c D (rr j)) ∧
        ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx j
          ((st+16*(j+1) : ℕ) : ℤ) ls (wbD3Nc c D (rr j) : ℕ) bad x20 x21 q cn b24 b25 ptr) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT j hj
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  have hD1 : ((D : ℤ) + 1) ≤ lim.word := by
    have : (D : ℤ) + 1 ≤ 4 := by omega
    omega
  have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
    omega
  have hrd : (dg + j : ℕ) < lim.space := by omega
  unfold wbD1Carry wbD1Fr
  refine IEnds.d0iteThen (T₁ := 100) (Q₁ := fun σ' r' => r' = r ∧
      σ'.mem = Function.update μ (dg+j) (wbD3Nd c D (rr j)) ∧
      ∃ b24 b25 : ℤ, σ'.loc = frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out, N, jx, (j : ℤ),
        ((st+16*j : ℕ) : ℤ), ls, (wbD3Nc c D (rr j) : ℕ), bad, x20, x21, q, cn, b24, b25, ptr])
    ⟨by simp [Cond.Safe, Expr.Safe, frame], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hc1 : c = 1 := by
      simp [Cond.Holds, Expr.val, frame] at h1
      exact_mod_cast h1
    subst hc1
    refine IEnds.d3ld2Then (A := dg) (B := j) (x := 24) _ (by simp) (by simp) (by omega) hsw hD.2 hD.1 (by norm_num) ?_
    simp only [setLocal]
    d0set (((D+1 : ℕ)) : ℤ)
    refine IEnds.d3ldThen (A := st+16*j) (x := 25) (c := 0) _ (by simp) (by omega) hsw (by simpa using l0) (by simpa using t0) (by norm_num) ?_
    simp only [setLocal]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      have h2' : D+1 = rr j := by simp [Cond.Holds, Expr.val, frame] at h2; exact_mod_cast h2
      refine IEnds.storeToThen (dg+j) 0 ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
      refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
      simp [wbD3Nd, h2']
    · intro h2
      have h2' : ¬ D+1 = rr j := by
        intro h; apply h2; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
      refine IEnds.storeToThen (dg+j) ((D+1 : ℕ) : ℤ) ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
      d0set (0 : ℤ)
      refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), ((rr j : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
      simp [wbD3Nd, h2']
  · intro h1
    have hc0 : c = 0 := by
      rcases hc with h | h
      · exact h
      · exfalso; apply h1; simp [Cond.Holds, Expr.val, frame, h]
    subst hc0
    refine IEnds.skip ⟨rfl, ?_, a24, a25, by simp [wbD3Nc]⟩
    simp only [wbD3Nd]
    simp only [if_neg (by omega : ¬ (0 = 1))]
    rw [← hD.1]; simp
  · rintro σ' r' ⟨rfl, hm, z24, z25, hl⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hl hm
    subst hl hm
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, z24, z25, ?_⟩
    simp

theorem wbD1_tab_of_eq {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {st n dg : ℕ} {rr lo ω : ℕ → ℕ}
    (hT : WBD1Tab μ r st n rr lo ω) (hdg : st+16*n ≤ dg) (hr : r ⊆ r')
    (h : ∀ z, st ≤ z → z < dg → μ' z = μ z) : WBD1Tab μ' r' st n rr lo ω := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h1, h2, h3⟩ := hT p hp
  refine ⟨?_, ?_, ?_, hr d, hr f, hr g, h1, h2, h3⟩
  · rw [h _ (by omega) (by omega)]; exact a
  · rw [h _ (by omega) (by omega)]; exact b
  · rw [h _ (by omega) (by omega)]; exact c

set_option maxHeartbeats 8000000 in
theorem wbD1_carry_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad x20 x21 q cn a24 a25 ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Carry) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        st ls 1 bad x20 x21 q cn a24 a25 ptr), μ⟩ r (130*n+20)
      fun σ' r' => r' = r ∧ (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = μ z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig rr (j+1) p) ∧
        ∃ y15 c' b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx y15
          ((st+16*n : ℕ) : ℤ) ls c' bad x20 x21 q cn b24 b25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out
        N jx y15 ((st+16*i : ℕ) : ℤ) ls ((wbD3Cin rr j i : ℕ) : ℤ) bad x20 x21 q cn b24 b25 ptr)) ∧ r' = r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = μ z) ∧
        (∀ p < n, σ'.mem (dg+p) = if p < i then (wbDig rr (j+1) p : ℤ) else (wbDig rr j p : ℤ))) n 120 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, fun z _ => rfl, fun p hp => by simpa using (hD p hp).1⟩
    simp [wbD1Fr, wbD3_cin_zero, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hout, hdig⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hout hdig hc
    subst hloc hr
    simp [frame, wbD1Fr] at hc
    subst hc
    have hT' : WBD1Tab mem' r' st n rr lo ω :=
      wbD1_tab_of_eq hT hdg subset_rfl (fun z h1 h2 => by rw [hout z (by omega)])
    have hDj : mem' (dg+i) = (wbDig rr j i : ℕ) ∧ ((dg+i : ℕ) : ℤ) ∈ r' := by
      refine ⟨?_, (hD i hi).2⟩
      have := hdig i hi
      simpa using this
    have hR := wbD1_carry_round (lim := lim) (P := P) (d := d) (N := N) (jx := jx) (ls := ls) (bad := bad)
      (x20 := x20) (x21 := x21) (q := q) (cn := cn) (ptr := ptr) (j := i) (c := wbD3Cin rr j i) (k := k) (W := W) (t := t) (rem := rem) (cap := cap) (off := off) (rl := rl) (rbase := rbase) (mul := mul) (out := out)
      hT' hi hDj (wbD3_dig_lt rr j i (hpos i hi)) (wbD3_cin_le rr j i) hdg hsp hsw hw16 b24 b25
    have hodo := wbD3_odo (e := rr) (u := j) (p := i) (fun q hq => hpos q (by omega)) (hpos i hi)
    refine hR.mono (by omega) ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, ?_, ?_⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr, hodo.2]
    · intro z hz
      rw [hm2, Function.update_of_ne (by omega)]
      exact hout z hz
    · intro p hp
      rw [hm2]
      by_cases hpj : p = i
      · subst hpj
        simp [hodo.1]
      · rw [Function.update_of_ne (by omega), hdig p hp]
        have : (p < i+1) ↔ p < i := by omega
        simp [this]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm, hdg'⟩ := h
    refine ⟨hr, hm, fun p hp => ?_, y15, _, b24, b25, hl⟩
    simpa [hp] using hdg' p hp
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Body` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: one outer round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_body_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hoj : out+j < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d wbD1Body ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N j a15 a16 a17 a18 a19 a20 a21
        a22 a23 a24 a25 a26), μ⟩ r (500*((n+1)*(W+1)))
      fun σ' r' => r' = insert ((out+j : ℕ) : ℤ) r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = Function.update μ (out+j)
          (wbFillG n k W t rem off rl rr lo ω (fun L => μ (rbase+L*mul)) j) z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig rr (j+1) p) ∧
        ∃ b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
          mul dg out N j b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26) := by
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hroot' : rbase + wbLsum n rr lo ω j * mul < dg := hroot.2
  have hX1 : n+1 ≤ (n+1)*(W+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : (t+1)*(W+1) ≤ (n+1)*(W+1) := Nat.mul_le_mul_right _ (by omega)
  have hcost : 100*n+20 + (100*k+20) + (150*((t+1)*(W+1))+20) + (100*n+20) + 120 ≤ 500*((n+1)*(W+1)) := by omega
  unfold wbD1Body wbD1Fr
  d0set (0 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (100*n+20) (wbD1_lsum_iends (lim := lim) (P := P) (d := d) (rbase := rbase) (mul := mul) (j := j) (sp := 0)
    hT hD hdg hsp hsw hw16 hmul hroot') ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y15, b24, b25, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = μ at hm
  subst hl hm
  simp only [wbD1Fr]
  have hoffw : ((off * 16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((off * 16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show off*16 ≤ lim.space by omega)
    omega
  have hstoff : ((st + 16 * off : ℕ) : ℤ) ≤ lim.word := by
    have : ((st + 16 * off : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*off ≤ lim.space by omega)
    omega
  have hdgoff : ((dg + off : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg + off : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+off ≤ lim.space by omega)
    omega
  have hoffw' : (off : ℤ) * 16 ≤ lim.word := by push_cast at hoffw; exact hoffw
  have hstoff' : (st : ℤ) + 16 * off ≤ lim.word := by push_cast at hstoff; linarith
  have hdgoff' : (dg : ℤ) + off ≤ lim.word := by push_cast at hdgoff; exact hdgoff
  d0set (0 : ℤ)
  d0set (((off * 16 : ℕ)) : ℤ)
  d0set (((st + 16 * off : ℕ)) : ℤ)
  d0set (((dg + off : ℕ)) : ℤ)
  refine IEnds.seq (100*k+20) (wbD1_tot_iends (lim := lim) (P := P) (d := d) (j := j) (sp := 0) (ptr := ((dg+off : ℕ) : ℤ))
    hT hD hok hdg hsp hsw hw16 hrl hk) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r'' ⟨rfl, hm, y15', b24', b25', sp', ptr', hl⟩
  obtain ⟨loc, m''⟩ := σ'
  change m'' = m' at hm
  subst hl hm
  simp only [wbD1Fr]
  have htotle : wbD1TotN (wbD1Rho rr lo j off rl) k ≤ k := by
    unfold wbD1TotN
    calc _ ≤ ∑ q ∈ range k, 1 := Finset.sum_le_sum (fun _ _ => by split <;> simp)
      _ = k := by simp
  have htotw : ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ) ≤ k := by exact_mod_cast htotle
    omega
  refine IEnds.d0iteThen (T₁ := 20) (Q₁ := fun σ' r2 => σ' = ⟨frame [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out,
      N, (j : ℕ), y15', sp', ((wbLsum n rr lo ω j * mul : ℕ) : ℤ), ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ),
      (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0), a20, a21, a22, a23, b24', b25', ptr'], m''⟩ ∧ r2 = r'')
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
  · intro h1
    have hlt : rem < wbD1TotN (wbD1Rho rr lo j off rl) k := by
      simp [Cond.Holds, Expr.val, frame] at h1; exact_mod_cast h1
    d0set (1 : ℤ)
    simp only [hlt, if_true]
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hlt : ¬ rem < wbD1TotN (wbD1Rho rr lo j off rl) k := by
      intro h; apply h1; simp [Cond.Holds, Expr.val, frame]; exact_mod_cast h
    d0set (0 : ℤ)
    simp only [hlt, if_false]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r2 ⟨rfl, rfl⟩
    refine IEnds.seq (150*((t+1)*(W+1))+20) (wbD1_win_iends (lim := lim) (P := P) (d := d) (j := j) (bad0 := (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0))
      hT hD hWk hk1 ht hok hdg hsp hsw hw16 hrl hk) ?_ (by simp [Expr.cost]; omega)
    rintro σ' r3 ⟨rfl, hm, y20, y21, q', c', b24'', b25'', hl⟩
    obtain ⟨loc, m3⟩ := σ'
    change m3 = m'' at hm
    subst hl hm
    simp only [wbD1Fr]
    have hb0 : (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) = 0 ∨
        (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) = 1 := by split <;> simp
    have hiff : wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
        (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1) = 0 ↔
        wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
      rw [wbD1_badseq_iff k t cap _ hb0, wbD1_owner_iff k W t rem _ ht, hcap]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc; rw [if_pos (by omega)] at h1; omega
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [if_neg h1], h2⟩
    have hojw : (out : ℤ) + j ≤ lim.word := by
      have : ((out + j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show out+j ≤ lim.space by omega)
      push_cast at this; omega
    have hrootw : ((rbase + wbLsum n rr lo ω j * mul : ℕ) : ℤ) ≤ lim.word := by
      have : ((rbase + wbLsum n rr lo ω j * mul : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show rbase + wbLsum n rr lo ω j * mul ≤ lim.space by omega)
      omega
    refine IEnds.d0iteThen (T₁ := 100) (Q₁ := fun σ' r4 => (∃ z24 : ℤ, σ'.loc = frame [(st : ℤ), n, k, W, t, rem, cap, off, rl,
        rbase, mul, dg, out, N, (j : ℕ), y15', sp', ((wbLsum n rr lo ω j * mul : ℕ) : ℤ),
        ((wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) : ℤ),
        wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
          (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1), y20, y21, q', c', z24, b25'', ptr']) ∧
        σ'.mem = Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j) ∧
        r4 = insert ((out+j : ℕ) : ℤ) r3)
      (by simp [Cond.Safe, Expr.Safe, frame]; omega) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
    · intro h1
      have hok0 : wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
        rw [← hiff]; simp [Cond.Holds, Expr.val, frame] at h1; exact h1
      have hV : wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j =
          m3 (rbase + wbLsum n rr lo ω j * mul) := by
        have hok0' : (wbOwnerOk k W t rem fun q => decide (lo (q+off)+wbDig rr j (q+off) = rl)) = true := hok0
        unfold wbFillG; simp only [hok0', if_true]
      refine IEnds.d3ld2Then (A := rbase) (B := wbLsum n rr lo ω j * mul) (x := 24) (a := 9) (b := 17)
        (m3 (rbase + wbLsum n rr lo ω j * mul)) (by simp) (by simp) (by omega) hsw hroot.1 rfl (by norm_num) ?_
      simp only [setLocal]
      refine IEnds.storeToThen (out+j) (m3 (rbase + wbLsum n rr lo ω j * mul))
        ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hoj⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      refine IEnds.skip ⟨⟨_, rfl⟩, ?_, rfl⟩
      rw [hV]
    · intro h1
      have hnok : ¬ wbOwnerOk k W t rem (wbD1Rho rr lo j off rl) = true := by
        rw [← hiff]; intro h; apply h1; simp [Cond.Holds, Expr.val, frame, h]
      have hV : wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j = 0 := by
        have hnok' : ¬ (wbOwnerOk k W t rem fun q => decide (lo (q+off)+wbDig rr j (q+off) = rl)) = true := hnok
        unfold wbFillG; rw [if_neg hnok']
      refine IEnds.storeToThen (out+j) 0
        ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hoj⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
      refine IEnds.skip ⟨⟨_, rfl⟩, ?_, rfl⟩
      rw [hV]
    · rintro σ' r4 ⟨⟨z24, hl⟩, hm, rfl⟩
      obtain ⟨loc, m4⟩ := σ'
      simp only at hl hm
      subst hl hm
      have hT2 : WBD1Tab (Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j))
          (insert ((out+j : ℕ) : ℤ) r3) st n rr lo ω :=
        wbD1_tab_of_eq hT hdg (Set.subset_insert _ _) (fun z h1 h2 => Function.update_of_ne (by omega) _ _)
      have hD2 : ∀ p < n, Function.update m3 (out+j) (wbFillG n k W t rem off rl rr lo ω (fun L => m3 (rbase+L*mul)) j) (dg+p)
          = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ insert ((out+j : ℕ) : ℤ) r3 := by
        intro p hp
        refine ⟨?_, Set.mem_insert_of_mem _ (hD p hp).2⟩
        rw [Function.update_of_ne (by omega)]
        exact (hD p hp).1
      d0set (1 : ℤ)
      d0set ((st : ℕ) : ℤ)
      refine (wbD1_carry_iends (lim := lim) (P := P) (d := d) (j := j) hT2 hD2 hdg hsp hsw hw16).mono (by simp [Expr.cost]; omega) ?_
      rintro σ'' r5 ⟨rfl, hout, hdig, y15x, cx, b24x, b25x, hl2⟩
      refine ⟨rfl, hout, hdig, y15x, ((st+16*n : ℕ) : ℤ), ((wbLsum n rr lo ω j * mul : ℕ) : ℤ), cx,
        wbD1BadSeq (fun s => wbWinCnt k W (wbD1Rho rr lo j off rl) s) t cap
          (if rem < wbD1TotN (wbD1Rho rr lo j off rl) k then (1 : ℤ) else 0) (t+1), y20, y21, q', c', b24x, b25x, ptr', ?_⟩
      rw [hl2]; rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Outer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the outer loop and the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The fill entry depends on the read only at its own letter sum. -/
theorem wbD1_fill_congr {n k W t rem off rl : ℕ} {rr lo ω : ℕ → ℕ} {R R' : ℕ → ℤ} {j : ℕ}
    (h : R (wbLsum n rr lo ω j) = R' (wbLsum n rr lo ω j)) :
    wbFillG n k W t rem off rl rr lo ω R j = wbFillG n k W t rem off rl rr lo ω R' j := by
  unfold wbFillG; split <;> simp [h]

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_outer_iends {mem μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 : ℤ}
    (hT : WBD1Tab mem r0 st n rr lo ω)
    (hmem : ∀ z, ¬ (dg ≤ z ∧ z < dg+n) → μ1 z = mem z)
    (hdig0 : ∀ p < n, μ1 (dg+p) = wbDig rr 0 p ∧ ((dg+p : ℕ) : ℤ) ∈ r1) (hr01 : r0 ⊆ r1)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hout : out+wbPre rr n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ∀ j < wbPre rr n, ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r0 ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d (Stmt.for 14 (v 13) wbD1Body)
      ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out (wbPre rr n : ℕ) a14 a15 a16 a17 a18 a19 a20 a21 a22
        a23 a24 a25 a26), μ1⟩ r1 (600*((wbPre rr n+1)*(n+1)*(W+1)))
      fun σ' r' => r1 ⊆ r' ∧
        (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
        (∀ j < wbPre rr n, ((out+j : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (out+j) = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j) := by
  have hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre rr n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre rr n ≤ lim.space by omega)
    omega
  have hX : 1 ≤ (n+1)*(W+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine IEnds.for (fun j σ' r' => (∃ c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 : ℤ,
      σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out (wbPre rr n : ℕ) c14 c15 c16 c17 c18 c19 c20
        c21 c22 c23 c24 c25 c26)) ∧ r1 ⊆ r' ∧
      (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
      (∀ j' < j, ((out+j' : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (out+j') = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j') ∧
      (∀ p < n, σ'.mem (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r')) (wbPre rr n) (500*((n+1)*(W+1))) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨0, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, ?_⟩, subset_rfl, ?_,
      fun j' hj' => absurd hj' (by omega), hdig0⟩
    · simp [wbD1Fr, update_frame_setLocal]
    · intro z hz
      apply hmem
      rcases hz with h1 | h1 <;> omega
  · rintro j σ' r' hj hc ⟨⟨c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, hloc⟩, hr, ha, hb, hc'⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hloc ha hb hc' hc
    subst hloc
    simp [frame, wbD1Fr] at hc
    subst hc
    have hT' : WBD1Tab m' r' st n rr lo ω :=
      wbD1_tab_of_eq hT hdg (hr01.trans hr) (fun z h1 h2 => ha z (Or.inl h2))
    have hR := wbD1_body_iends (lim := lim) (P := P) (d := d) (N := ((wbPre rr n : ℕ) : ℤ)) (j := j)
      (a15 := c15) (a16 := c16) (a17 := c17) (a18 := c18) (a19 := c19) (a20 := c20) (a21 := c21) (a22 := c22)
      (a23 := c23) (a24 := c24) (a25 := c25) (a26 := c26) hT' hc' hk1 hWk ht hok hcap hmul hdg hsp hdo
      (by omega) hsw hw16 hrl hk ⟨hr (hr01 (hroot j hj).1), (hroot j hj).2⟩
    have hVfix : wbFillG n k W t rem off rl rr lo ω (fun L => m' (rbase+L*mul)) j =
        wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j :=
      wbD1_fill_congr (show m' (rbase + wbLsum n rr lo ω j * mul) = mem (rbase + wbLsum n rr lo ω j * mul) from ha _ (Or.inl (hroot j hj).2))
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hout2, hdig2, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, hl2⟩
    have hnr : ∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → ¬ (dg ≤ z ∧ z < dg+n) := by
      intro z hz; rcases hz with h | h <;> omega
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 14 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
    · exact hr.trans (Set.subset_insert _ _)
    · intro z hz
      show σ''.mem z = mem z
      rw [hout2 z (hnr z hz), Function.update_of_ne (by omega)]
      exact ha z hz
    · intro j' hj'
      show ((out+j' : ℕ) : ℤ) ∈ insert _ r' ∧ σ''.mem (out+j') = _
      have hn2 : ¬ (dg ≤ out+j' ∧ out+j' < dg+n) := by omega
      by_cases hjj : j' = j
      · subst hjj
        refine ⟨Set.mem_insert _ _, ?_⟩
        rw [hout2 _ hn2, Function.update_self, hVfix]
      · refine ⟨Set.mem_insert_of_mem _ (hb j' (by omega)).1, ?_⟩
        rw [hout2 _ hn2, Function.update_of_ne (by omega)]
        exact (hb j' (by omega)).2
    · intro p hp
      exact ⟨hdig2 p hp, Set.mem_insert_of_mem _ (hc' p hp).2⟩
  · intro σ' r' _ h
    obtain ⟨-, hr, ha, hb, -⟩ := h
    exact ⟨hr, ha, fun j hj => hb j hj⟩
  · rintro j σ' r' hj hc ⟨⟨c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem wbD1_main_iends {mem : ℕ → ℤ} {r0 : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ}
    (hT : WBD1Tab mem r0 st n rr lo ω)
    (hk1 : 1 ≤ k) (hWk : W ≤ k) (ht : t < k) (hok : off+k ≤ n) (hcap : cap = rem*W/k)
    (hmul : 1 ≤ mul) (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hdo : dg+n ≤ out)
    (hout : out+wbPre rr n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word)
    (hk : (k : ℤ) ≤ lim.word)
    (hroot : ∀ j < wbPre rr n, ((rbase+wbLsum n rr lo ω j*mul : ℕ) : ℤ) ∈ r0 ∧ rbase+wbLsum n rr lo ω j*mul < dg) :
    IEnds lim P d wbD1Main ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out 0 0 0 0 0 0 0 0 0 0 0 0 0 0), mem⟩ r0
      (700*((wbPre rr n+1)*(n+1)*(W+1)))
      fun σ' r' => r0 ⊆ r' ∧
        (∀ z, (z < dg ∨ out+wbPre rr n ≤ z) → σ'.mem z = mem z) ∧
        oracleLightDenseSpan r' out (wbPre rr n) ∧
        ∀ j < wbPre rr n, σ'.mem (out+j) = wbFillG n k W t rem off rl rr lo ω (fun L => mem (rbase+L*mul)) j := by
  have hpos : ∀ q < n, 1 ≤ rr q := fun q hq => (hT q hq).2.2.2.2.2.2.1
  have hNp : 0 < wbPre rr n := wbD3_pre_pos rr hpos
  have hNw : ((wbPre rr n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre rr n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre rr n ≤ lim.space by omega)
    omega
  have hX1 : n+1 ≤ (wbPre rr n+1)*(n+1)*(W+1) := by
    calc n+1 ≤ (wbPre rr n+1)*(n+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hcost : 600*((wbPre rr n+1)*(n+1)*(W+1)) + (40*n+20) + (40*n+20) + 10 ≤ 700*((wbPre rr n+1)*(n+1)*(W+1)) := by
    have : 2*(n+1) ≤ (wbPre rr n+1)*(n+1)*(W+1) := by
      calc 2*(n+1) ≤ (wbPre rr n+1)*(n+1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    omega
  unfold wbD1Main wbD1Fr
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (40*n+20) (wbD1_prod_iends (lim := lim) (P := P) (d := d) (x16 := 0) hT hdg hsp hsw hNw hw16) ?_
    (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y15, b24, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  simp only [wbD1Fr]
  refine IEnds.seq (40*n+20) (wbD1_zero_iends (lim := lim) (P := P) (d := d) hsp hsw hw16) ?_
    (by simp [Expr.cost]; omega)
  rintro σ' r1 ⟨⟨z15, hl⟩, hW⟩
  obtain ⟨loc, μ1⟩ := σ'
  simp only at hl hW
  subst hl
  obtain ⟨w1, w2, w3, w4⟩ := hW
  refine (wbD1_outer_iends (lim := lim) (P := P) (d := d) (N := 0) (mem := m') (μ1 := μ1) (r0 := r') (r1 := r1)
    hT (fun z hz => w1 z (by omega)) (fun p hp => ⟨by simpa [wbDig] using w2 p hp, by simpa using w4 p hp⟩) w3
    hk1 hWk ht hok hcap hmul hdg hsp hdo hout hsw hw16 hrl hk hroot).mono (by simp [Expr.cost]; omega) ?_
  rintro σ'' r'' ⟨h1, h2, h3⟩
  refine ⟨w3.trans h1, h2, ?_, fun j hj => (h3 j hj).2⟩
  intro i hi0 hi1
  have hin : i.toNat < wbPre rr n := by omega
  have := (h3 i.toNat hin).1
  have e : (out : ℤ) + i = ((out + i.toNat : ℕ) : ℤ) := by push_cast; omega
  rw [e]; exact this

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD1Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBVO_fill_done : type_of% @frontierL2WBVO_fill := by
  refine ⟨{ lib := wbD1Lib, entry := 0, C := 700, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n k W t rem cap off rl rbase mul dg out Bd rr lo ω hT hmul hlo hk1 hWk ht hok
    hrem hcap hroot hdg hdo hout hdep hsw hw
  have hb0 : P[base+0]? = some wbD1Main := by
    rw [hInst 0 (by simp [wbD1Lib])]; simp [wbD1Lib]
  refine IMeets.of_body hb0 ?_
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h1 : (16 : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by
      have : 16 ≤ Bd+rl+2^16*(n+1) := by nlinarith [Nat.zero_le n, Nat.zero_le Bd, Nat.zero_le rl]
      exact_mod_cast this
    omega
  have hrlw : (rl : ℤ) ≤ lim.word := by
    have : ((rl : ℕ) : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hkw : (k : ℤ) ≤ lim.word := by
    have : ((k : ℕ) : ℤ) ≤ ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) := by
      exact_mod_cast (show k ≤ Bd+rl+2^16*(n+1) by nlinarith [Nat.zero_le Bd, Nat.zero_le rl])
    omega
  have hTab : WBD1Tab mem live st n rr lo ω := fun p hp => by
    obtain ⟨a, b, c, d1, d2, d3, e1, e2⟩ := hT p hp
    exact ⟨a, b, c, d1, d2, d3, e1, e2, hlo p hp⟩
  have e0 : wbD1Fr st n k W t rem cap off rl rbase mul dg out 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
      [(st : ℤ), n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out] ++ List.replicate 14 0 := by
    simp [wbD1Fr]
  have hM := wbD1_main_iends (lim := lim) (P := P) (d := d) (mem := mem) (r0 := live) hTab hk1 hWk ht hok hcap hmul hdg
    (by omega) hdo hout hsw hw16 hrlw hkw (fun j hj => ⟨(hroot j hj).1, (hroot j hj).2.1⟩)
  rw [e0, frame_append_zeros] at hM
  refine hM.mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_fill_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabD3Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def wbD3Lib (_ : ℕ) : Program := [wbD3Main]

theorem frontierL2WBVO_emit_done : type_of% @frontierL2WBVO_emit := by
  refine ⟨{ lib := wbD3Lib, entry := 0, C := 400, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n Y b0 stride dg e cm ym sg hT hk hs1 hinj hY hdg hsp hdep hsw hw
  have hb0 : P[base+0]? = some wbD3Main := by
    rw [hInst 0 (by simp [wbD3Lib])]; simp [wbD3Lib]
  refine IMeets.of_body hb0 ?_
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h1 : (16 : ℤ) ≤ ((2^16*(n+1) : ℕ) : ℤ) := by
      have : 16 ≤ 2^16*(n+1) := by nlinarith [Nat.zero_le n]
      exact_mod_cast this
    omega
  have e0 : wbD3Fr st n Y b0 stride dg 0 0 0 0 0 0 0 0 0 0 =
      [(st : ℤ), n, Y, b0, stride, dg] ++ List.replicate 10 0 := by
    simp [wbD3Fr]
  have hM := wbD3_main_iends (lim := lim) (P := P) (d := d) (mem := mem) (r0 := live) (st := st) (n := n)
    (Y := Y) (b0 := b0) (stride := stride) (dg := dg) (e := e) (cm := cm) (ym := ym) (sg := sg)
    hT hk hs1 hinj hY hdg hsp hsw hw16
  rw [e0, frame_append_zeros] at hM
  refine hM.mono le_rfl ?_
  rintro σ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_emit_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabDjMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one rare set (`Dg`), the proof
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
theorem frontierL2WBVO_J_of_done : type_of% @frontierL2WBVO_J_of := by
  intro D0 D1 D2 D3
  refine ⟨{
    lib := wbJLib D0 D1 D2 D3
    entry := 0
    C := D0.C+2*D1.C+8*D2.C+D3.C+200
    depth := max (max D0.depth D1.depth) (max D2.depth D3.depth)+1
    spec := ?_ }⟩
  intro base P hInst lim d mem live k W t rem cap jf mt rbase mul b0 stride a Bd opp J hk hW5 ht hrem
    hcap hJ hJL hMat hmul hR hstr hcode hjf hmt hsp hdep hsw hwd
  obtain ⟨hb0, hI0, hI1, hI2, hI3⟩ := wbJLib_installed D0 D1 D2 D3 hInst
  have hW : W ≤ k := by omega
  obtain ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩ := wbm_siteFacts_done opp t J hk hW ht
  obtain ⟨hC1, hC2, hC3, hC4⟩ := wbm_costD_done opp t J hk hW5 ht
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := wbj_word k Bd hk
  have hdep' : d+(max (max D0.depth D1.depth) (max D2.depth D3.depth)+1) ≤ lim.depth := hdep
  have hdd : d < lim.depth := by omega
  have hArD : 70*k+8+16^k ≤ wbArD k := by
    unfold wbArD
    have : 16^k ≤ (2*k+1)*16^k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hP12 : 12^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
  have hPr : wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 16^k := hF6.trans hP12
  have hE : wbPre (wbReS k W opp t) (2*k) = wbQ k W := hC3
  have h4k : (4:ℕ)^(2*k) = 16^k := by rw [pow_mul]; norm_num
  have hwc : ∀ x : ℕ, x ≤ wbWord k Bd → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hwd
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = (wbQ k W+1)*(2*k+1) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y0 := by rw [hY0]; nlinarith
  have hkY : k+1 ≤ Y0 := by rw [hY0]; nlinarith
  refine IMeets.of_body hb0 ?_
  unfold wbJBody
  refine IEnds.mono (T := D0.C*Y0+2*(D1.C*Y0)+8*(D2.C*Y0)+D3.C*Y0+100) ?_ ?_ (fun _ _ h => h)
  swap
  · have : (D0.C+2*D1.C+8*D2.C+D3.C+200)*((wbQ k W+1)*(2*k+1)) =
      D0.C*Y0+2*(D1.C*Y0)+8*(D2.C*Y0)+D3.C*Y0+200*Y0 := by rw [hY0]; ring
    show _ ≤ (D0.C+2*D1.C+8*D2.C+D3.C+200)*((wbQ k W+1)*(2*k+1))
    rw [this] <;> omega
  set r : ℕ → ℕ := fun p => wbRin (wbCls k W opp t J p) with hr
  set s : ℕ → ℕ := fun p => wbRout (wbCls k W opp t J p) with hs
  set lo : ℕ → ℕ := fun p => wbLo (wbCls k W opp t J p) with hlo
  have hA1 : a+34*k+wbPre r (2*k) ≤ lim.space := by omega
  have hA0 : a+34*k ≤ lim.space := by omega
  have hA2 : (a:ℤ)+34*k ≤ lim.space := by exact_mod_cast hA0
  have hsw' : (lim.space : ℤ) ≤ lim.word := hsw
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  -- v13 := 2k
  refine IEnds.setToThen (((2*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;> omega
  · simp [Expr.val, frame] <;> omega
  · simp [Expr.cost] <;> omega
  -- v14 := a+16·v13
  refine IEnds.setToThen (((a+32*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · simp [Expr.val, frame, setLocal] <;> omega
  · simp [Expr.cost] <;> omega
  -- v15 := v14+v13
  refine IEnds.setToThen (((a+34*k : ℕ)) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · simp [Expr.val, frame, setLocal] <;> omega
  · simp [Expr.cost] <;> omega
  -- v16 := of·k
  refine IEnds.setToThen ((((if opp then k else 0 : ℕ)) : ℕ) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · cases opp <;> simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · cases opp <;> simp [Expr.val, frame, setLocal]
  · simp [Expr.cost] <;> omega
  -- v17 := 3-of
  refine IEnds.setToThen ((((if opp then 2 else 3 : ℕ)) : ℕ) : ℤ) ⟨?_,?_⟩ (reads_reg rfl) ?_ ?_
  · cases opp <;> simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le] <;> omega
  · cases opp <;> simp [Expr.val, frame, setLocal]
  · simp [Expr.cost] <;> omega
  -- D0
  have h0 := D0.spec (base+1) P hI0 lim (d+1) mem live k W t jf mt a opp J hk hW ht hJ hJL (by omega)
    (by omega) (by omega) (by omega) hsw (hwc _ hw1)
  have h0' := h0.mono (T' := D0.C*Y0) (Nat.mul_le_mul_left _ hkY) (fun _ _ _ h => h)
  refine IEnds.callToThen h0' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₀ μ₁ live₁ ⟨hL1, hF1m, hTab⟩
  -- the site table
  have hS : ∀ p < 2*k, μ₁ (a+16*p) = (r p : ℤ) ∧ μ₁ (a+16*p+1) = (s p : ℤ) ∧
      μ₁ (a+16*p+2) = (wbReS k W opp t p : ℤ) ∧ μ₁ (a+16*p+3) = (lo p : ℤ) ∧
      μ₁ (a+16*p+4) = (wbOmega k p : ℤ) ∧ μ₁ (a+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
      μ₁ (a+16*p+6) = (wbYm k W opp t J p : ℤ) ∧ μ₁ (a+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
      μ₁ (a+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ) ∧
      (∀ i < 9, ((a+16*p+i : ℕ) : ℤ) ∈ live₁) := by
    intro p hp
    obtain ⟨hl,m0,m1,m2,m3,m4,m5,m6,m7,m8⟩ := hTab p hp
    exact ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,hl⟩
  have hSr : ∀ p < 2*k, 1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4 ∧ 1 ≤ wbReS k W opp t p ∧
      wbReS k W opp t p ≤ 4 ∧ wbCls k W opp t J p < 6 := by
    intro p hp
    obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := hF1 p hp
    exact ⟨c1,c2,c3,c4,c5,c6,c0⟩
  have hRd : ∀ j < wbPre r (2*k), rbase+wbLsum (2*k) r lo (wbOmega k) j*mul < a ∧
      ((rbase+wbLsum (2*k) r lo (wbOmega k) j*mul : ℕ) : ℤ) ∈ live ∧
      |mem (rbase+wbLsum (2*k) r lo (wbOmega k) j*mul)| ≤ Bd := fun j hj =>
    let h := hR _ (hF2 j hj)
    ⟨h.2.2, h.1, h.2.1⟩
  have hw1D : Bd+(if opp then 2 else 3)+2^16*(2*k+1) ≤ wbWord k Bd := by
    have : (if opp then 2 else 3) ≤ 3 := by split_ifs <;> omega
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left this Bd) _) hw2
  -- D1
  have h1 := D1.spec (base+1+(D0.lib (base+1)).length) P hI1 lim (d+1) μ₁ live₁ a (2*k) k W t rem cap
    (if opp then k else 0) (if opp then 2 else 3) rbase mul (a+32*k) (a+34*k) Bd r lo (wbOmega k)
    (fun p hp => by
      obtain ⟨m0,-,-,m3,m4,-,-,-,-,hl⟩ := hS p hp
      obtain ⟨c1,c2,-⟩ := hSr p hp
      exact ⟨m0,m3,m4,hl 0 (by norm_num),hl 3 (by norm_num),hl 4 (by norm_num),c1,c2⟩)
    hmul (fun p _ => by show wbLo (wbCls k W opp t J p) ≤ 4; unfold wbLo; split_ifs <;> omega)
    hk hW ht (by split_ifs <;> omega) hrem hcap
    (fun j hj => by
      obtain ⟨c1,c2,c3⟩ := hRd j hj
      refine ⟨hL1 c2,by omega,?_⟩
      rw [hF1m _ (Or.inl c1)]; exact c3)
    (by omega) (by omega) hA1 (by omega) hsw
    (hwc (Bd+(if opp then 2 else 3)+2^16*(2*k+1)) hw1D)
  have hT1 : (wbPre r (2*k)+1)*(2*k+1)*(W+1) ≤ 2*Y0 := by
    rw [hY0]; exact hC1.trans (le_of_eq (by ring))
  have h1' := h1.mono (T' := 2*(D1.C*Y0)) (by
      calc _ ≤ D1.C*(2*Y0) := Nat.mul_le_mul_left _ hT1
        _ = _ := by ring) (fun _ _ _ h => h)
  refine IEnds.callToThen h1' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₁ μ₂ live₂ ⟨hL2, hF2m, hD2s, hFill⟩
  have hM2 : ∀ z < a+32*k, μ₂ z = μ₁ z := fun z hz => hF2m z (Or.inl hz)
  have hRd1 : ∀ j < wbPre r (2*k), |μ₁ (rbase+wbLsum (2*k) r lo (wbOmega k) j*mul)| ≤ Bd := by
    intro j hj
    obtain ⟨c1,-,c3⟩ := hRd j hj
    rw [hF1m _ (Or.inl c1)]; exact c3
  have hXb : ∀ j < wbPre r (2*k), |wbFillG (2*k) k W t rem (if opp then k else 0)
      (if opp then 2 else 3) r lo (wbOmega k) (fun L => μ₁ (rbase+L*mul)) j| ≤ Bd := fun j hj =>
    wbj_fill_abs _ _ _ _ _ _ _ _ _ _ _ _ _ (hRd1 j hj)
  have hT2 : wbYCost (2*k) r s+(2*k+1)^2 ≤ 8*Y0 := by
    rw [hY0]; exact hC2.trans (le_of_eq (by ring))
  have hYS : a+34*k+wbYSpan (2*k) r s ≤ lim.space := by omega
  -- D2
  have h2 := D2.spec (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)
    P hI2 lim (d+1) μ₂ live₂ a (2*k) (a+34*k) Bd r s (fun p => mt+16*wbCls k W opp t J p)
    (fun p o c => wbMat (wbCls k W opp t J p) o c)
    (fun j => wbFillG (2*k) k W t rem (if opp then k else 0) (if opp then 2 else 3) r lo (wbOmega k)
      (fun L => μ₁ (rbase+L*mul)) j)
    (fun p hp => by
      obtain ⟨m0,m1,-,-,-,-,-,-,m8,hl⟩ := hS p hp
      obtain ⟨c1,c2,c3,c4,-⟩ := hSr p hp
      have e1 : a+16*p < a+32*k := by omega
      have e2 : a+16*p+1 < a+32*k := by omega
      have e3 : a+16*p+8 < a+32*k := by omega
      refine ⟨by rw [hM2 _ e1]; exact m0, by rw [hM2 _ e2]; exact m1, by rw [hM2 _ e3]; exact m8,
        ?_, ?_, ?_, c1, c2, c3, c4⟩
      · exact hL2 (hl 0 (by norm_num))
      · exact hL2 (hl 1 (by norm_num))
      · exact hL2 (hl 8 (by norm_num)))
    (fun p hp => by
      obtain ⟨c1,c2,c3,c4,-,-,c7⟩ := hSr p hp
      refine ⟨by omega, fun o ho c hc => ?_⟩
      have hlt : 16*wbCls k W opp t J p+4*o+c < 96 := by omega
      obtain ⟨hm1,hm2⟩ := hMat _ hlt
      have e : mt+16*wbCls k W opp t J p+4*o+c = mt+(16*wbCls k W opp t J p+4*o+c) := by omega
      rw [e]
      refine ⟨?_,?_,wbm_mat_abs_done _ _ _⟩
      · rw [hM2 _ (by omega), hF1m _ (Or.inl (by omega)), hm1]
        have := wbm_matList_done (wbCls k W opp t J p) o c c7 (by omega) (by omega)
        rw [← this]
      · exact hL2 (hL1 hm2))
    (fun j hj => ⟨by rw [hFill j hj], hXb j hj⟩) hD2s (by omega) hYS (by omega) hsw
    (hwc _ (by rw [h4k]; exact hw3))
  have h2' := h2.mono (T' := 8*(D2.C*Y0)) (by
      calc _ ≤ D2.C*(8*Y0) := Nat.mul_le_mul_left _ hT2
        _ = _ := by ring) (fun _ _ _ h => h)
  refine IEnds.callToThen h2' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₂ μ₃ live₃ ⟨hret, hL3, hF3m, hD3s, hY⟩
  subst hret
  have hM3 : ∀ z < a+32*k, μ₃ z = μ₁ z := fun z hz => by
    rw [hF3m z (Or.inl (by omega)), hM2 z hz]
  have hT3 : (wbPre (wbReS k W opp t) (2*k)+1)*(2*k+1) ≤ Y0 := by
    rw [hE, hY0]
  have hAb : ∀ p o d, |wbMat (wbCls k W opp t J p) o d| ≤ 1 := fun p o d => wbm_mat_abs_done _ _ _
  have hYSe : wbYSpan (2*k) r s = wbYOut (2*k) r s+wbPre s (2*k) := rfl
  -- D3
  have h3 := D3.spec (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length+
      (D2.lib (base+1+(D0.lib (base+1)).length+(D1.lib (base+1+(D0.lib (base+1)).length)).length)).length)
    P hI3 lim (d+1) μ₃ live₃ a (2*k) (a+34*k+wbYOut (2*k) r s) b0 stride (a+32*k)
    (wbReS k W opp t) (wbCmS k W opp t) (wbYm k W opp t J) (wbSg k W opp t J)
    (fun p hp => by
      obtain ⟨-,-,m2,-,-,m5,m6,m7,-,hl⟩ := hS p hp
      obtain ⟨-,-,-,-,c5,c6,-⟩ := hSr p hp
      have e2 : a+16*p+2 < a+32*k := by omega
      have e5 : a+16*p+5 < a+32*k := by omega
      have e6 : a+16*p+6 < a+32*k := by omega
      have e7 : a+16*p+7 < a+32*k := by omega
      refine ⟨by rw [hM3 _ e2]; exact m2, by rw [hM3 _ e5]; exact m5, by rw [hM3 _ e6]; exact m6,
        by rw [hM3 _ e7]; exact m7, fun i hi _ => hL3 (hL2 (hl i (by omega))), c5, c6⟩)
    (fun u hu => hcode _ (hF3 u hu)) hstr (fun u hu u' hu' h => hF4 u hu u' hu' h)
    (fun u hu => by
      have hlt := hF5 u hu
      have hYb := hY _ hlt
      refine ⟨?_, by omega, by omega, ?_⟩
      · have := hD3s ((wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u : ℕ) : ℤ) (by positivity)
          (by exact_mod_cast hlt)
        push_cast at this ⊢
        exact this
      · rw [hYb]
        refine le_trans (wbm_yatesBound_done (2*k) r s (fun p o c => wbMat (wbCls k W opp t J p) o c) _ Bd
          hAb hXb _) ?_
        exact hwc _ (le_trans (Nat.mul_le_mul_right Bd hF6) hw4))
    (by omega) (by omega) (by omega) hsw (hwc _ (by simpa using hw5))
  have h3' := h3.mono (T' := D3.C*Y0) (Nat.mul_le_mul_left _ hT3) (fun _ _ _ h => h)
  refine IEnds.callToThen h3' ⟨?_,?_⟩ ?_ hdd ?_ ?_
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val, frame, setLocal]
  · intro y hy
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> exact reads_reg rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret₃ μ₄ live₄ ⟨hL4, hF4m, hE4⟩
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  refine IEnds.setTo 0 ⟨by simpa [Expr.Safe] using hw0,by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  dsimp only
  refine ⟨hL1.trans (hL2.trans (hL3.trans hL4)),?_,?_⟩
  · intro z hz
    have h4 : μ₄ z = μ₃ z := by
      refine hF4m z ?_
      rcases hz with ⟨hz1,hz2⟩|hz
      · exact Or.inl ⟨by omega, fun u hu => hz2 _ (hF3 u hu)⟩
      · exact Or.inr (by omega)
    rw [h4]
    rcases hz with ⟨hz1,hz2⟩|hz
    · rw [hM3 z (by omega), hF1m z (Or.inl hz1)]
    · rw [hF3m z (Or.inr (by omega)), hF2m z (Or.inr (by omega)), hF1m z (Or.inr (by omega))]
  · intro u hu
    obtain ⟨hl,hv⟩ := hE4 u hu
    refine ⟨hl,?_⟩
    change μ₄ (b0+stride*wbLin (2*k) (wbReS k W opp t) (wbCmS k W opp t) u) = _
    rw [hv, hY _ (hF5 u hu)]
    unfold wbVal
    dsimp only
    congr 1
    refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
    refine wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
    rw [hF1m _ (Or.inl (hRd j hj).1)]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_J_of_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC1Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, C: the code of the graded rare-set visitor

Registers: `0 k, 1 W, 2 of, 3 t, 4 rem, 5 mt, 6 rbase, 7 mul, 8 b00, 9 stride, 10 a` (the frame),
`11 cap, 12 j, 13 jf (= a+W), 14 a' (= a+2W+4), 15 c, 16 more, 17 i, 18 tmp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The cap `rem*W/k` by counting. -/
def wbCCap : Stmt :=
  .set 11 (k 0) ;; .set 18 (v 4 *' v 1) ;;
  .while ((v 11 +' k 1) *' v 0 <' v 18 +' k 1) (.set 11 (v 11 +' k 1) ;; .skip)

/-- One rare set: flags, call, next subset. -/
def wbCInner (pStep pJ : ℕ) : Stmt :=
  Stmt.for 17 (v 1) (.store (v 13 +' v 17) (k 0) ;; .skip) ;;
  Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (k 1) ;; .skip) ;;
  .set 18 (v 8 +' v 15) ;;
  .call pJ [v 0, v 1, v 2, v 3, v 4, v 11, v 13, v 5, v 6, v 7, v 18, v 9, v 14] 18 ;;
  .set 15 (v 15 +' k 1) ;;
  .call pStep [v 12, v 1, v 10] 16

/-- One size. -/
def wbCOuter (pSuf pStep pJ : ℕ) : Stmt :=
  .call pSuf [v 12, v 10, k 0] 18 ;; .set 16 (k 1) ;;
  .while (k 0 <' v 16) (wbCInner pStep pJ) ;; .set 12 (v 12 +' k 1) ;; .skip

def wbCBody (pSuf pStep pJ : ℕ) : Stmt :=
  .set 13 (v 10 +' v 1) ;; .set 14 (v 13 +' (v 1 +' k 4)) ;; wbCCap ;;
  .set 12 (k 0) ;; .set 15 (k 0) ;;
  .while (v 12 <' v 11 +' k 1) (wbCOuter pSuf pStep pJ) ;; .set 0 (k 0)

def wbCLib (Dj : WBJ) (base : ℕ) : Program :=
  [wbCBody (base+1) (base+3) (base+4+Dj.entry), selectorSubsetSuffixBody, selectorSubsetPivotBody,
    selectorSubsetStepBody (base+2) (base+1)] ++ Dj.lib (base+4)

/-- The register list. -/
def wbCFr (k W ob t rem mt rb mul b00 stride a cap j jf ap c more i tmp : ℤ) : List ℤ :=
  [k, W, ob, t, rem, mt, rb, mul, b00, stride, a, cap, j, jf, ap, c, more, i, tmp]

theorem wbCLib_installed (Dj : WBJ) {P : Program} {base : ℕ} (h : Installed P base (wbCLib Dj base)) :
    P[base+0]? = some (wbCBody (base+1) (base+3) (base+4+Dj.entry)) ∧
    P[base+1]? = some selectorSubsetSuffixBody ∧ P[base+2]? = some selectorSubsetPivotBody ∧
    P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)) ∧
    Installed P (base+4) (Dj.lib (base+4)) := by
  unfold wbCLib at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := h 0 (by simp); simpa using this
  · have := h 1 (by simp); simpa using this
  · have := h 2 (by simp); simpa using this
  · have := h 3 (by simp); simpa using this
  · intro i hi
    have := h (4+i) (by simp; omega)
    rw [show base+(4+i) = base+4+i by omega] at this
    rw [this, List.getElem?_append_right (by simp)]
    simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC3Flags` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbC_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf : ℕ}
    {ob t x11 x12 x14 x15 x16 x17 x18 : ℤ} (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 17 (v 1) (.store (v 13 +' v 17) (Light.k 0) ;; .skip))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12 (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r
      (40*W+20)
      fun σ' r' => (∃ y17 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12
          (jf : ℕ) x14 x15 x16 y17 x18)) ∧ WrR jf (fun _ => 0) 0 W μ σ'.mem r r' := by
  have hnw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y17 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a
      x11 x12 (jf : ℕ) x14 x15 x16 y17 x18)) ∧ WrR jf (fun _ => 0) 0 j μ σ'.mem r r') W 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbCFr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y17, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbCFr] at hc
    unfold wbCFr
    have hdj : ((jf+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((jf+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show jf+j ≤ lim.space by omega)
      omega
    d0store (jf+j) (0 : ℤ)
    refine IEnds.skip ⟨hc, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 17 _ = _
      rw [update_frame_setLocal]
      simp [wbCFr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y17, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbCFr, frame], trivial⟩

theorem wbC_exists_succ (jf j : ℕ) (A : ℕ → ℕ) (z : ℕ) :
    (∃ i < j+1, z = jf + A i) ↔ (∃ i < j, z = jf + A i) ∨ z = jf + A j := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact Or.inl ⟨i, h', h⟩
    · exact Or.inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨j, by omega, h⟩

set_option maxHeartbeats 4000000 in
theorem wbC_setflags_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf j : ℕ}
    {ob t x11 x14 x15 x16 x17 x18 : ℤ} (A : ℕ → ℕ) (hjf : jf = a+W) (hj : j ≤ W)
    (hA : ∀ i < j, μ (a+i) = A i ∧ A i < W ∧ ((a+i : ℕ) : ℤ) ∈ r) (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (Light.k 1) ;; .skip))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r
      (40*j+20)
      fun σ' r' => (∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j
          (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ z, σ'.mem z = if ∃ i < j, z = jf + A i then 1 else μ z) ∧ r ⊆ r' ∧
        ∀ i < j, ((jf + A i : ℕ) : ℤ) ∈ r' := by
  have hnw : (j : ℤ) ≤ lim.word := by
    have : (j : ℤ) ≤ lim.space := by exact_mod_cast (show j ≤ lim.space by omega)
    omega
  refine IEnds.for (fun n σ' r' => (∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a
      x11 j (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ z, σ'.mem z = if ∃ i < n, z = jf + A i then 1 else μ z) ∧ r ⊆ r' ∧
        ∀ i < n, ((jf + A i : ℕ) : ℤ) ∈ r') j 20 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x18, ?_⟩, fun z => by simp, le_rfl, fun i hi => absurd hi (by omega)⟩
    simp [wbCFr, update_frame_setLocal]
  · rintro n σ' r' hn hc ⟨⟨y17, y18, hloc⟩, hmem, hr, hlive⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc hmem
    subst hloc
    simp [frame, wbCFr] at hc
    subst hc
    obtain ⟨hAn, hAW, hAr⟩ := hA n hn
    have hmn : mem (a+n) = A n := by
      rw [hmem, if_neg, hAn]
      rintro ⟨i, hi, h⟩; omega
    have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 (n : ℕ) y18), mem⟩)
      (r := r') (a := 10) (b := 17) (A := a) (B := n) (by simp [wbCFr, frame]) (by simp [wbCFr, frame])
      (by omega) hsw (hr hAr)
    have hAj : ((jf + A n : ℕ) : ℤ) ≤ lim.word := by
      have : ((jf + A n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show jf + A n ≤ lim.space by omega)
      omega
    unfold wbCFr at hl ⊢
    refine IEnds.setToThen ((A n : ℕ) : ℤ) ⟨hl.1, by rw [hl.2.1]; exact hmn⟩ hl.2.2 (by simp [Expr.cost]) ?_
    simp only [setLocal]
    d0store (jf + A n) (1 : ℤ)
    refine IEnds.skip ⟨by simp [frame], ⟨(n+1 : ℕ), ((A n : ℕ) : ℤ), ?_⟩, ?_, ?_, ?_⟩
    · show Function.update _ 17 _ = _
      rw [update_frame_setLocal]
      simp [wbCFr]
    · intro z
      show Function.update mem (jf + A n) 1 z = _
      by_cases hz : z = jf + A n
      · subst hz
        simp only [Function.update_self]
        rw [if_pos ⟨n, by omega, rfl⟩]
      · rw [Function.update_of_ne hz, hmem]
        simp only [wbC_exists_succ, hz, or_false]
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases h : i = n
      · subst h; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hlive i (by omega))
  · intro σ' r' _ h
    exact h
  · rintro n σ' r' hn hc ⟨⟨y17, y18, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbCFr, frame], trivial⟩

set_option maxHeartbeats 4000000 in
theorem wbC_flags_then {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a jf j : ℕ}
    {ob t x11 x14 x15 x16 x17 x18 : ℤ} (A : ℕ → ℕ) (hjf : jf = a+W) (hj : j ≤ W)
    (hA : ∀ i < j, μ (a+i) = A i ∧ A i < W ∧ ((a+i : ℕ) : ℤ) ∈ r) (hsp : jf+W ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) {s : Stmt}
    {Q : State → Set ℤ → Prop} {T : ℕ} (hT : 80*W+60 ≤ T)
    (hs : ∀ σ' r', ((∃ y17 y18 : ℤ, σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j
          (jf : ℕ) x14 x15 x16 y17 y18)) ∧
        (∀ x < W, σ'.mem (jf+x) = if ∃ i < j, A i = x then 1 else 0) ∧
        (∀ z, (z < jf ∨ jf+W ≤ z) → σ'.mem z = μ z) ∧ r ⊆ r' ∧ ∀ x < W, ((jf + x : ℕ) : ℤ) ∈ r') →
        IEnds lim P d s σ' r' (T-(80*W+60)) Q) :
    IEnds lim P d (Stmt.for 17 (v 1) (.store (v 13 +' v 17) (Light.k 0) ;; .skip) ;;
        (Stmt.for 17 (v 12) (.set 18 (M (v 10 +' v 17)) ;; .store (v 13 +' v 18) (Light.k 1) ;; .skip) ;; s))
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 j (jf : ℕ) x14 x15 x16 x17 x18), μ⟩ r T Q := by
  refine IEnds.seq (40*W+20) (wbC_zero_iends (k := k) (W := W) (rem := rem) (mt := mt) (rb := rb)
    (mul := mul) (b00 := b00) (stride := stride) (a := a) (jf := jf) (x12 := (j : ℤ)) (hsp := hsp) hsw hw16) ?_ (by omega)
  rintro σ1 r1 ⟨⟨y17, hl1⟩, hZ1, hZ2, hZ3, hZ4⟩
  obtain ⟨loc1, mem1⟩ := σ1
  simp only [Nat.add_zero] at hl1 hZ1 hZ2 hZ3 hZ4
  subst hl1
  refine IEnds.seq (40*j+20) (wbC_setflags_iends (μ := mem1) (r := r1) (k := k) (W := W) (rem := rem) (mt := mt)
    (rb := rb) (mul := mul) (b00 := b00) (stride := stride) (a := a) (jf := jf) (j := j) A hjf hj ?_ hsp hsw hw16) ?_ (by omega)
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := hA i hi
    refine ⟨?_, h2, hZ3 h3⟩
    rw [hZ1 _ (Or.inl (by omega))]; exact h1
  · rintro σ' r' ⟨hl, hm, hr, hlv⟩
    refine IEnds.mono (hs σ' r' ⟨hl, fun x hx => ?_, fun z hz => ?_, hZ3.trans hr, fun x hx => ?_⟩) (by omega) (fun _ _ h => h)
    · rw [hm, hZ2 x hx]
      simp only [Nat.add_left_cancel_iff, eq_comm]
    · rw [hm, if_neg, hZ1 z hz]
      rintro ⟨i, hi, h⟩
      obtain ⟨-, h2, -⟩ := hA i hi
      omega
    · by_cases hx' : ∃ i < j, A i = x
      · obtain ⟨i, hi, h⟩ := hx'
        have := hlv i hi
        rwa [h] at this
      · exact hr (hZ4 x hx)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC2Cap` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbC_cap_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W rem mt rb mul b00 stride a : ℕ}
    {ob t : ℤ} {x11 x12 x13 x14 x15 x16 x17 x18 : ℤ} (hk : 1 ≤ k)
    (hKW : ((rem*W+k+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbCCap
      ⟨frame (wbCFr k W ob t rem mt rb mul b00 stride a x11 x12 x13 x14 x15 x16 x17 x18), μ⟩ r
      (30*(rem*W/k)+60)
      fun σ' r' => σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a ((rem*W/k : ℕ) : ℤ)
        x12 x13 x14 x15 x16 x17 ((rem*W : ℕ) : ℤ)) ∧ σ'.mem = μ ∧ r' = r := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hKW
  have hKW' : (rem : ℤ)*W + k + 2 ≤ lim.word := by exact_mod_cast hKW
  have hkw : (k : ℤ) ≤ lim.word := by omega
  have hrw : (rem : ℤ)*W ≤ lim.word := by
    have : (0 : ℤ) ≤ k := by positivity
    omega
  obtain ⟨n, hn⟩ : ∃ n, rem*W/k = n := ⟨_, rfl⟩
  have hlt : ∀ i, i < n → (i+1)*k ≤ rem*W := fun i hi =>
    (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have hge : rem*W < (n+1)*k := by
    by_contra h
    have := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (not_lt.mp h)
    omega
  have hnk : n*k ≤ rem*W := by rw [← hn]; exact Nat.div_mul_le_self _ _
  rw [hn]
  unfold wbCCap wbCFr
  d0set (0 : ℤ)
  d0set (((rem*W : ℕ)) : ℤ)
  refine IEnds.mono (IEnds.while (c := (v 11 +' Light.k 1) *' v 0 <' v 18 +' Light.k 1)
    (fun i σ' r' => σ'.loc = frame (wbCFr k W ob t rem mt rb mul b00 stride a (i : ℤ)
        x12 x13 x14 x15 x16 x17 ((rem*W : ℕ) : ℤ)) ∧ σ'.mem = μ ∧ r' = r) n 12
    ⟨?_, rfl, rfl⟩ ?_ ?_) ?_ (fun _ _ h => h)
  · simp [wbCFr, frame]
  · rintro i σ' r' hi ⟨hl, hm, hr⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hl hm hr
    subst hl hm hr
    have hle' : (((i+1)*k : ℕ) : ℤ) ≤ ((rem*W : ℕ) : ℤ) := by exact_mod_cast hlt i hi
    have hnn : (0 : ℤ) ≤ ((i+1)*k : ℕ) := by positivity
    push_cast at hle' hnn
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, wbCFr, frame, abs_le, -abs_mul]
      push_cast
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (i : ℤ) + 1 ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;> nlinarith
    · simp [Cond.Holds, Expr.val, Op.eval, wbCFr, frame]
      push_cast; nlinarith
    · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
    · have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (i : ℤ) + 1 ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      unfold wbCFr
      d0set ((i+1 : ℕ) : ℤ)
      refine IEnds.skip ⟨?_, rfl, rfl⟩
      simp [wbCFr]
  · rintro σ' r' ⟨hl, hm, hr⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hl hm hr
    subst hl hm hr
    have hle' : ((rem*W : ℕ) : ℤ) < (((n+1)*k : ℕ) : ℤ) := by exact_mod_cast hge
    have hnn : (0 : ℤ) ≤ ((n+1)*k : ℕ) := by positivity
    have hdk' : ((n*k : ℕ) : ℤ) ≤ ((rem*W : ℕ) : ℤ) := by exact_mod_cast hnk
    push_cast at hle' hnn hdk'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, wbCFr, frame, abs_le, -abs_mul]
      push_cast
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hin : (n : ℤ) ≤ (rem : ℤ)*W := by nlinarith
      have hrw0 : (0 : ℤ) ≤ (rem : ℤ)*W := by positivity
      refine ⟨⟨⟨?_,?_,?_⟩,?_,?_⟩,?_,?_,?_⟩ <;> nlinarith
    · simp [Cond.Holds, Expr.val, Op.eval, wbCFr, frame]
      push_cast; nlinarith
    · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
    · exact ⟨by simp [wbCFr], rfl, rfl⟩
  · simp [Cond.cost, Expr.cost]; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC4Ctx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The hypotheses of the `WBTD` spec, bundled. -/
structure WBCCtx (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ)
    (k W t rem mt rbase mul b00 stride a Bd : ℕ) : Prop where
  hk : 1 ≤ k
  h5 : 5*W ≤ k
  ht : t < k
  hrem : rem ≤ k
  hmat : WBMatAt mem live mt
  hmul : 1 ≤ mul
  hdat : ∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a
  hstr : 2^W ≤ stride
  hcode : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a
  hmt : mt+96 ≤ a
  hd1 : ∀ code < 4^(2*k), ∀ c < 2^W, ∀ i < 96, mt+i ≠ b00+c+stride*code
  hd2 : ∀ L < 12^k, ∀ code < 4^(2*k), ∀ c < 2^W, rbase+L*mul ≠ b00+c+stride*code
  hsp : a+wbArC k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word

/-- One finished rare set. -/
def wbCDone (k W : ℕ) (opp : Bool) (t rem rbase mul b00 stride : ℕ) (mem0 μ : ℕ → ℤ) (r : Set ℤ)
    (j q : ℕ) : Prop :=
  ∀ u < wbE k W opp t, ((b00+(l2wcPre W j+q)+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ r ∧
    μ (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) =
      wbVal k W opp t rem (wbJof W j q) (fun L => mem0 (rbase+L*mul)) u

/-- The scribbling frame. -/
def wbCMem (k W : ℕ) (b00 stride a : ℕ) (mem0 μ : ℕ → ℤ) : Prop :=
  ∀ z, ((z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) ∨ a+wbArC k W ≤ z) →
    μ z = mem0 z

theorem wbC_pre_le (W j : ℕ) (hj : j ≤ W) : l2wcPre W (j+1) ≤ 2^W := by
  unfold l2wcPre
  calc ∑ i ∈ Finset.range (j+1), W.choose i ≤ ∑ i ∈ Finset.range (W+1), W.choose i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = 2^W := Nat.sum_range_choose W

theorem wbC_pre_succ (W j : ℕ) : l2wcPre W (j+1) = l2wcPre W j + W.choose j := by
  unfold l2wcPre; rw [Finset.sum_range_succ]

theorem wbC_cell_ne {b00 stride c1 c2 x y W : ℕ} (hs : 2^W ≤ stride) (h1 : c1 < 2^W)
    (h2 : c2 < 2^W) (hne : c1 ≠ c2) : b00+c1+stride*x ≠ b00+c2+stride*y := by
  intro h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have : stride*(x+1) ≤ stride*y := Nat.mul_le_mul_left _ hxy
    nlinarith
  · subst hxy; omega
  · have : stride*(y+1) ≤ stride*x := Nat.mul_le_mul_left _ hxy
    nlinarith

theorem wbC_done_keep {k W : ℕ} {opp : Bool} {t rem rbase mul b00 stride : ℕ} {mem0 μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {j q : ℕ} (hr : r ⊆ r') (hD : wbCDone k W opp t rem rbase mul b00 stride mem0 μ r j q)
    (hm : ∀ u < wbE k W opp t,
      μ' (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) = μ (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u)) :
    wbCDone k W opp t rem rbase mul b00 stride mem0 μ' r' j q := fun u hu =>
  ⟨hr (hD u hu).1, by rw [hm u hu]; exact (hD u hu).2⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC5Aux` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbC_Jof_eq {W j : ℕ} (hj : j ≤ W) (q x : ℕ) :
    wbJof W j q x = decide (∃ i < j, (selectorSubsetSequence hj q).coords i = x) := by
  unfold wbJof wbChCo
  rw [dif_pos hj]
  simp [Finset.mem_range]

theorem wbC_pre_mono (W : ℕ) {a b : ℕ} (h : a ≤ b) : l2wcPre W a ≤ l2wcPre W b := by
  unfold l2wcPre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbC_cnum_lt {W j q : ℕ} (hj : j ≤ W) (hq : q < W.choose j) : l2wcPre W j + q < 2^W := by
  have := wbC_pre_le W j hj
  rw [wbC_pre_succ] at this
  omega

theorem wbC_cnum_ne {W j q j' q' : ℕ} (hj : j' < j) (hq : q' < W.choose j') :
    l2wcPre W j' + q' < l2wcPre W j := by
  have := wbC_pre_mono W (show j'+1 ≤ j by omega)
  rw [wbC_pre_succ] at this
  omega

theorem wbC_seq_valid {W j : ℕ} (hj : j ≤ W) (t i : ℕ) (hi : i < j) :
    (selectorSubsetSequence hj t).coords i < W :=
  (selectorSubsetSequence hj t).coords_valid.1 i hi

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC6Visit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The emitted value depends on the data only at the roots. -/
theorem wbC_val_congr {k W : ℕ} (opp : Bool) {t rem : ℕ} (J : ℕ → Bool) (R₁ R₂ : ℕ → ℤ) (u : ℕ)
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (h : ∀ L < 12^k, R₁ L = R₂ L) :
    wbVal k W opp t rem J R₁ u = wbVal k W opp t rem J R₂ u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

/-- The invariant of the inner loop, before subset `tt` of size `j`. -/
def wbCInv (k W t rem mt rb mul b00 stride a : ℕ) (opp : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (hj : j ≤ W) (tt : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y17 y18 : ℤ, σ.loc = frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a
      ((rem*W/k : ℕ) : ℤ) j ((a+W : ℕ) : ℤ) ((a+2*W+4 : ℕ) : ℤ) ((l2wcPre W j+tt : ℕ) : ℤ)
      (if tt < W.choose j then 1 else 0) y17 y18)) ∧
  (∀ i < j, σ.mem (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ)) ∧
  wbCMem k W b00 stride a mem0 σ.mem ∧ live0 ⊆ r ∧ oracleLightDenseSpan r a j ∧
  (∀ j' < j, ∀ q < W.choose j', wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j' q) ∧
  (∀ q < tt, wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j q)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbC_visit_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W) {tt : ℕ} (htt : tt < W.choose j)
    {σ : State} {r : Set ℤ} (hI : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj tt σ r) :
    IEnds lim P d (wbCInner (base+3) (base+4+Dj.entry)) σ r
      (Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500)
      (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj (tt+1)) := by
  obtain ⟨⟨y17, y18, hloc⟩, hco, hmem, hlive, hdense, hdone1, hdone2⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hco hmem hdone1 hdone2
  subst hloc
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hkw : (k : ℤ) ≤ lim.word := by
    have h := hc.hword
    unfold wbWord at h
    push_cast at h
    have : (k : ℤ) < 16^(k+1) := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 16) : k+1 < 16^(k+1)).trans' (by omega)
    nlinarith [pow_pos (by norm_num : (0:ℤ) < 16) (k+1), (Nat.cast_nonneg (α := ℤ) Bd), (Nat.cast_nonneg (α := ℤ) k)]
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h := hc.hword
    unfold wbWord at h
    push_cast at h
    have h1 : (16 : ℤ) ≤ 16^(k+1) := by
      calc (16:ℤ) = 16^1 := by norm_num
        _ ≤ 16^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (0 : ℤ) ≤ Bd := Nat.cast_nonneg _
    have h3 : (0 : ℤ) ≤ 2^17*((k:ℤ)+1) := by positivity
    nlinarith
  have hsp2 : a+W+W ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hA : ∀ i < j, mem (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ) ∧
      (selectorSubsetSequence hj tt).coords i < W ∧ ((a+i : ℕ) : ℤ) ∈ r := fun i hi =>
    ⟨hco i hi, wbC_seq_valid hj tt i hi, by simpa using hdense i (by omega) (by exact_mod_cast hi)⟩
  unfold wbCInner
  refine wbC_flags_then (lim := lim) (P := P) (d := d) (μ := mem) (r := r) (k := k) (W := W)
    (rem := rem) (mt := mt) (rb := rb) (mul := mul) (b00 := b00) (stride := stride) (a := a)
    (jf := a+W) (j := j) (ob := (if opp then 1 else 0)) (t := t) (x11 := ((rem*W/k : ℕ) : ℤ))
    (x14 := ((a+2*W+4 : ℕ) : ℤ)) (x15 := ((l2wcPre W j+tt : ℕ) : ℤ))
    (x16 := (if tt < W.choose j then 1 else 0)) (x17 := y17) (x18 := y18)
    (fun i => (selectorSubsetSequence hj tt).coords i) rfl hj hA (by omega) hc.hsw hw16 (by omega) ?_
  rintro ⟨loc1, mem1⟩ r1 ⟨⟨z17, z18, hl1⟩, hfl, hF1, hr1, hlv1⟩
  simp only at hl1 hfl hF1
  subst hl1
  have hcn := wbC_cnum_lt hj htt
  have hcode0 := hc.hcode 0 (by positivity) (l2wcPre W j+tt) hcn
  have hb0 : b00+(l2wcPre W j+tt) < a := by simpa [add_assoc] using hcode0
  have haw : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast (show a ≤ lim.space by have := hc.hsp; omega)
    omega
  have hb0w : (b00 : ℤ) + ((l2wcPre W j : ℕ) : ℤ) + tt ≤ lim.word := by
    have : ((b00+(l2wcPre W j+tt) : ℕ) : ℤ) ≤ a := by exact_mod_cast hb0.le
    push_cast at this; omega
  have hread : ∀ z, z < a → (∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) → mem1 z = mem0 z := by
    intro z hz hne
    rw [hF1 z (Or.inl (by omega))]
    exact hmem z (Or.inl ⟨hz, hne⟩)
  unfold wbCFr
  have hflags : ∀ x < W, mem1 (a+W+x) = if wbJof W j tt x then 1 else 0 := by
    intro x hx
    rw [hfl x hx, wbC_Jof_eq hj]
    by_cases h : ∃ i < j, (selectorSubsetSequence hj tt).coords i = x <;> simp [h]
  have hspan : oracleLightDenseSpan r1 ((a+W : ℕ) : ℤ) (W : ℤ) := by
    intro i h0 h1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hlv1 n (by omega)
    rw [← Nat.cast_add]; exact_mod_cast this
  have hmat : WBMatAt mem1 r1 mt := by
    intro i hi
    obtain ⟨h1, h2⟩ := hc.hmat i hi
    refine ⟨?_, hr1 (hlive (h2))⟩
    rw [hread (mt+i) (by have := hc.hmt; omega) (fun code hcd c hc' => hc.hd1 code hcd c hc' i hi), h1]
  have hdat : ∀ L < 12^k, ((rb+L*mul : ℕ) : ℤ) ∈ r1 ∧ |mem1 (rb+L*mul)| ≤ Bd ∧ rb+L*mul < a+2*W+4 := by
    intro L hL
    obtain ⟨h1, h2, h3⟩ := hc.hdat L hL
    refine ⟨hr1 (hlive h1), ?_, by omega⟩
    rw [hread _ h3 (fun code hcd c hc' => hc.hd2 L hL code hcd c hc')]
    exact h2
  have hcodeJ : ∀ code < 4^(2*k), (b00+(l2wcPre W j+tt))+stride*code < a+2*W+4 := fun code hcd => by
    have := hc.hcode code hcd (l2wcPre W j+tt) hcn
    omega
  have hstr1 : 1 ≤ stride := le_trans (Nat.one_le_two_pow) hc.hstr
  have hspJ := Dj.spec (base+4) P hJ lim (d+1) mem1 r1 k W t rem (rem*W/k) (a+W) mt rb mul
    (b00+(l2wcPre W j+tt)) stride (a+2*W+4) Bd opp (wbJof W j tt)
    hc.hk hc.h5 hc.ht hc.hrem rfl hflags hspan hmat hc.hmul hdat hstr1 hcodeJ (by omega)
    (by have := hc.hmt; omega) (by have := hc.hsp; unfold wbArC at this; omega) (by omega) hsw hc.hword
  d0set (((b00+(l2wcPre W j+tt) : ℕ)) : ℤ)
  refine IEnds.callToThen (hspJ.mono le_rfl (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ2 r2 ⟨hr12, hF2, hE2⟩
  have hcellA : ∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a := hc.hcode
  have hm2c : ∀ z, a ≤ z → z < a+2*W+4 → μ2 z = mem1 z := by
    intro z h1 h2
    refine hF2 z (Or.inl ⟨h2, fun code hcd => ?_⟩)
    have := hcellA code hcd (l2wcPre W j+tt) hcn
    omega
  have hm2hi : ∀ z, a+wbArC k W ≤ z → μ2 z = mem1 z := by
    intro z h1
    refine hF2 z (Or.inr ?_)
    unfold wbArC at h1; omega
  have hm2cell : ∀ c1 < 2^W, c1 ≠ l2wcPre W j+tt → ∀ code < 4^(2*k),
      μ2 (b00+c1+stride*code) = mem1 (b00+c1+stride*code) := by
    intro c1 h1 hne code hcd
    refine hF2 _ (Or.inl ⟨by have := hcellA code hcd c1 h1; omega, fun code' hcd' => ?_⟩)
    have := wbC_cell_ne (b00 := b00) (stride := stride) (x := code) (y := code') hc.hstr h1 hcn hne
    omega
  have hm1cell : ∀ c1 < 2^W, ∀ code < 4^(2*k), mem1 (b00+c1+stride*code) = mem (b00+c1+stride*code) := by
    intro c1 h1 code hcd
    refine hF1 _ (Or.inl ?_)
    have := hcellA code hcd c1 h1
    omega
  have hstr_a : stride < a := by
    have := hc.hcode 1 (by have : 1 < 4^(2*k) := Nat.one_lt_pow (by omega) (by norm_num); exact this) 0 (Nat.one_le_two_pow)
    omega
  have hcw : ((l2wcPre W j : ℕ) : ℤ) + tt + 1 ≤ lim.word := by
    have h1 : l2wcPre W j + tt + 1 ≤ a := by have := hc.hstr; omega
    have : ((l2wcPre W j + tt + 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast h1
    push_cast at this; omega
  -- the sequence facts
  have hav : ∀ i < j, (selectorSubsetSequence hj tt).coords i < W := fun i hi => wbC_seq_valid hj tt i hi
  have haS : ∀ i < j, (selectorSubsetSequence hj (tt+1)).coords i =
      if selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0 ∨
          i < selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1
        then (selectorSubsetSequence hj tt).coords i
      else (selectorSubsetSequence hj tt).coords (selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1)+1+
        (i-(selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1)) :=
    fun i hi => selectorSubsetSequence_step hj htt hi
  have haE : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0 ↔ ¬ tt+1 < W.choose j :=
    selectorSubsetSequence_stop hj htt
  have hA2 : ∀ i < j, μ2 (a+i) = (((selectorSubsetSequence hj tt).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [hm2c _ (by omega) (by omega), hF1 _ (Or.inl (by omega))]
    exact hco i hi
  have hspan2 : oracleLightDenseSpan r2 (a : ℤ) (j : ℤ) := fun i h0 h1 =>
    hr12 (hr1 (hdense i h0 h1))
  d0set (((l2wcPre W j+(tt+1) : ℕ)) : ℤ)
  have hone : (1 : ℤ) ≤ lim.word := by omega
  have hWw : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by have := hc.hsp; omega)
    omega
  refine IEnds.callTo (l2wc_step_imeets (d := d+1) (k := j) (n := W) (ptr := a) (μ := μ2) (r := r2)
    (fun i => (selectorSubsetSequence hj tt).coords i) hStep hPivot hSuffix hA2 hav hj
    (by have := hc.hsp; omega) hWw hsw hone (by omega) hspan2) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret3 μ3 r3 ⟨hst, hr23, hd3⟩
  dsimp only at hst
  have hcodeT : ∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k) := fun u hu =>
    (wbm_siteFacts_done (W := W) opp t (fun _ => false) hk1 (by have := hc.h5; omega) hc.ht).2.2.1 u hu
  have hK3 : ∀ z, (z < a ∨ a+j ≤ z) → μ3 z = μ2 z := by
    intro z hz
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst; rw [hst.2]
    · rw [if_neg hq] at hst; exact hst.2.2 z (by simp only [Outside]; omega)
  have hret : ret3 = (if tt+1 < W.choose j then 1 else 0) := by
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst; rw [hst.1, if_neg (haE.1 hq)]
    · rw [if_neg hq] at hst; rw [hst.1, if_pos (by by_contra h; exact hq (haE.2 h))]
  have hcoord3 : ∀ i < j, μ3 (a+i) = (((selectorSubsetSequence hj (tt+1)).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [haS i hi]
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j = 0
    · rw [if_pos hq] at hst
      rw [hst.2, if_pos (Or.inl hq)]; exact hA2 i hi
    · rw [if_neg hq] at hst
      rw [hst.2.1 i hi]
      by_cases hi' : i < selectorSubsetPivot (selectorSubsetSequence hj tt).coords W j j-1
      · simp [hq, hi']
      · simp [hq, hi']
  have hmz : ∀ z, (z < a ∧ ∀ code < 4^(2*k), z ≠ b00+(l2wcPre W j+tt)+stride*code) → μ3 z = mem z := by
    intro z ⟨hza, hnc⟩
    rw [hK3 z (Or.inl hza), hF2 z (Or.inl ⟨by omega, hnc⟩), hF1 z (Or.inl (by omega))]
  have hcell3 : ∀ c1 < 2^W, c1 ≠ l2wcPre W j+tt → ∀ code < 4^(2*k),
      μ3 (b00+c1+stride*code) = mem (b00+c1+stride*code) := by
    intro c1 h1 hne code hcd
    have := hcellA code hcd c1 h1
    rw [hK3 _ (Or.inl this), hm2cell c1 h1 hne code hcd, hm1cell c1 h1 code hcd]
  have hr3 : r ⊆ r3 := hr1.trans (hr12.trans hr23)
  unfold wbCInv
  refine ⟨⟨z17, ret, ?_⟩, hcoord3, ?_, hlive.trans hr3, hd3, ?_, ?_⟩
  · rw [hret]; simp [wbCFr, frame, setLocal]
  · intro z hz
    show μ3 z = mem0 z
    rcases hz with hz | hz
    · rw [hmz z ⟨hz.1, fun code hcd => hz.2 code hcd _ hcn⟩, hmem z (Or.inl hz)]
    · have h2 : a+j ≤ z := by unfold wbArC at hz; omega
      rw [hK3 z (Or.inr h2), hm2hi z hz, hF1 z (Or.inr (by unfold wbArC at hz; omega))]
      exact hmem z (Or.inr hz)
  · intro j' hj' q hq
    refine wbC_done_keep hr3 (hdone1 j' hj' q hq) fun u hu => ?_
    exact hcell3 _ (wbC_cnum_lt (by omega) hq) (by have := wbC_cnum_ne (W := W) (j := j) (q := 0) hj' hq; omega) _ (hcodeT u hu)
  · intro q hq
    by_cases hqt : q = tt
    · subst hqt
      intro u hu
      obtain ⟨hl2, hv2⟩ := hE2 u hu
      refine ⟨hr23 hl2, ?_⟩
      show μ3 _ = _
      rw [hK3 _ (Or.inl (by have := hcellA _ (hcodeT u hu) (l2wcPre W j+q) hcn; omega)), hv2]
      refine wbC_val_congr opp _ _ _ u hk1 (by have := hc.h5; omega) hc.ht fun L hL => ?_
      obtain ⟨-, -, h3⟩ := hc.hdat L hL
      rw [hread _ h3 (fun code hcd c hc' => hc.hd2 L hL code hcd c hc')]
    · refine wbC_done_keep hr3 (hdone2 q (by omega)) fun u hu => ?_
      exact hcell3 _ (by have := wbC_cnum_lt hj (show q < W.choose j by omega); exact this) (by omega) _ (hcodeT u hu)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC7Inner` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbC_inner_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W)
    {σ : State} {r : Set ℤ} (hI : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj 0 σ r) :
    IEnds lim P d (.while (Light.k 0 <' v 16) (wbCInner (base+3) (base+4+Dj.entry))) σ r
      (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+10)
      (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj (W.choose j)) := by
  have hCpos : 0 < W.choose j := Nat.choose_pos hj
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hc.hword; unfold wbWord at this
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at *; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  refine IEnds.mono (IEnds.while (c := Light.k 0 <' v 16)
    (wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj) (W.choose j)
    (Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500) hI ?_ ?_) ?_ (fun _ _ h => h)
  · intro i σ' r' hi hIi
    have hv16 : σ'.loc 16 = 1 := by
      obtain ⟨⟨y17, y18, hl⟩, -⟩ := hIi
      rw [hl]; simp [wbCFr, frame, hi]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, ?_⟩
    · simp [Cond.Holds, Expr.val, hv16]
    · exact wbC_visit_iends Dj hJ hSuffix hPivot hStep hc hdep hj hi hIi
  · intro σ' r' hIn
    have hv16 : σ'.loc 16 = 0 := by
      obtain ⟨⟨y17, y18, hl⟩, -⟩ := hIn
      rw [hl]; simp [wbCFr, frame]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, hIn⟩
    simp [Cond.Holds, Expr.val, hv16]
  · have hc3 : (Light.k 0 <' v 16).cost = 3 := by decide
    rw [hc3]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = Dj.C*((wbQ k W+1)*(2*k+1))+200*W+500 := ⟨_, rfl⟩
    have e1 : Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510 = Y+10 := by omega
    rw [← hY, e1]
    have h1 : W.choose j*(3+1+Y) ≤ W.choose j*(Y+10) := Nat.mul_le_mul_left _ (by omega)
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC8Outer` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The invariant of the outer loop, before size `j`. -/
def wbCOut (k W t rem mt rb mul b00 stride a : ℕ) (opp : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y16 y17 y18 : ℤ, σ.loc = frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a
      ((rem*W/k : ℕ) : ℤ) j ((a+W : ℕ) : ℤ) ((a+2*W+4 : ℕ) : ℤ) ((l2wcPre W j : ℕ) : ℤ) y16 y17 y18)) ∧
  wbCMem k W b00 stride a mem0 σ.mem ∧ live0 ⊆ r ∧
  (∀ j' < j, ∀ q < W.choose j', wbCDone k W opp t rem rb mul b00 stride mem0 σ.mem r j' q)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbC_outer_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem0 live0 k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) {j : ℕ} (hj : j ≤ W)
    {σ : State} {r : Set ℤ} (hI : wbCOut k W t rem mt rb mul b00 stride a opp mem0 live0 j σ r) :
    IEnds lim P d (wbCOuter (base+1) (base+3) (base+4+Dj.entry)) σ r
      (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+100*W+300)
      (wbCOut k W t rem mt rb mul b00 stride a opp mem0 live0 (j+1)) := by
  obtain ⟨⟨y16, y17, y18, hloc⟩, hmem, hlive, hdone⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hmem hdone
  subst hloc
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hsp2 : a+W+W ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hc.hword; unfold wbWord at this
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at *; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  have hjw : (j : ℤ) ≤ lim.word := by
    have : (j : ℤ) ≤ lim.space := by exact_mod_cast (show j ≤ lim.space by omega)
    omega
  have h0w : (0 : ℤ) ≤ lim.word := by omega
  unfold wbCOuter wbCFr
  refine IEnds.callToThen (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := a) (first := 0)
    (μ := mem) (r := r) hSuffix (by omega) (by simpa using hjw) hsw hone) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · simpa [Expr.Safe] using h0w
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ1 r1 ⟨hv1, hso1, hr1, hd1⟩
  have hCpos : 0 < W.choose j := Nat.choose_pos hj
  have hcodeT : ∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k) := fun u hu =>
    (wbm_siteFacts_done (W := W) opp t (fun _ => false) hk1 (by have := hc.h5; omega) hc.ht).2.2.1 u hu
  d0set (1 : ℤ)
  have hI0 : wbCInv k W t rem mt rb mul b00 stride a opp mem0 live0 j hj 0
      ⟨frame [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rb, mul, b00, stride, a,
        ((rem*W/k : ℕ) : ℤ), j, ((a+W : ℕ) : ℤ), ((a+2*W+4 : ℕ) : ℤ), ((l2wcPre W j : ℕ) : ℤ), 1, y17, ret], μ1⟩ r1 := by
    refine ⟨⟨y17, ret, ?_⟩, ?_, ?_, ?_, hd1, ?_, fun q hq => absurd hq (by omega)⟩
    · simp [wbCFr, hCpos]
    · intro i hi
      show μ1 (a+i) = _
      rw [hv1 i hi, selectorSubsetSequence_first hj i hi]; simp
    · intro z hz
      show μ1 z = mem0 z
      rw [hso1 z (by simp only [Outside]; rcases hz with ⟨h,_⟩ | h
                     · omega
                     · unfold wbArC at h; omega)]
      exact hmem z hz
    · exact hlive.trans hr1
    · intro j' hj' q hq
      refine wbC_done_keep hr1 (hdone j' hj' q hq) fun u hu => ?_
      have := hc.hcode _ (hcodeT u hu) _ (wbC_cnum_lt (show j' ≤ W by omega) hq)
      exact hso1 _ (by simp only [Outside]; omega)
  refine IEnds.seq (W.choose j*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+510)+10)
    (wbC_inner_iends Dj hJ hSuffix hPivot hStep hc hdep hj hI0) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro ⟨loc', mem'⟩ r' ⟨⟨y17', y18', hl'⟩, hco', hmem', hlive', hdense', hdone1', hdone2'⟩
  simp only at hl' hmem' hdone1' hdone2'
  subst hl'
  unfold wbCFr
  d0set ((j+1 : ℕ) : ℤ)
  refine IEnds.skip ⟨⟨0, y17', y18', ?_⟩, hmem', hlive', ?_⟩
  · rw [wbC_pre_succ]; simp [wbCFr]
  · intro j' hj' q hq
    by_cases hjj : j' = j
    · subst hjj; exact hdone2' q hq
    · exact hdone1' j' (by omega) q hq

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC9Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbC_whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by rw [Finset.sum_range_zero]; omega, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun q _ => by rw [show i+(q+1) = i+1+q by omega] :
        ∀ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) = (c.cost+1+b (i+1+q)))]
      simp only [Nat.add_zero]
      omega
  have := aux n 0 σ r (by omega) hI
  simpa only [Nat.zero_add] using this

theorem wbC_cap_le {k W rem : ℕ} (hrem : rem ≤ k) : rem*W/k ≤ W :=
  Nat.div_le_of_le_mul (by nlinarith)

theorem wbC_sum_bound (W cap Y Z : ℕ) :
    ∑ i ∈ Finset.range (cap+1), (5+1+(W.choose i*Y+Z+300)) + 6 =
      wbBall W cap*Y + (cap+1)*(Z+306) + 6 := by
  unfold wbBall l2wcPre
  have : ∀ i ∈ Finset.range (cap+1), (5+1+(W.choose i*Y+Z+300)) = W.choose i*Y + (Z+306) := fun i _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

set_option maxHeartbeats 8000000 in
theorem wbC_main_iends (Dj : WBJ) {base : ℕ} (hJ : Installed P (base+4) (Dj.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem : ℕ → ℤ} {live : Set ℤ} {k W t rem mt rb mul b00 stride a Bd : ℕ} {opp : Bool}
    (hc : WBCCtx lim mem live k W t rem mt rb mul b00 stride a Bd)
    (hdep : d + Dj.depth + 3 ≤ lim.depth) :
    IEnds lim P d (wbCBody (base+1) (base+3) (base+4+Dj.entry))
      ⟨frame (wbCFr k W (if opp then 1 else 0) t rem mt rb mul b00 stride a 0 0 0 0 0 0 0 0), mem⟩ live
      (wbBall W (rem*W/k)*(Dj.C*((wbQ k W+1)*(2*k+1))+200*W+520)+(rem*W/k+1)*(100*W+310)+
        30*(rem*W/k)+200)
      (fun σ' r' => live ⊆ r' ∧ wbCMem k W b00 stride a mem σ'.mem ∧
        ∀ j ≤ rem*W/k, ∀ q < W.choose j, wbCDone k W opp t rem rb mul b00 stride mem σ'.mem r' j q) := by
  have hk1 := hc.hk
  have hsw := hc.hsw
  have hW5 := hc.h5
  have hsp2 : a+W+W+4 ≤ lim.space := by have := hc.hsp; unfold wbArC wbArD at this; omega
  have hcapW := wbC_cap_le (k := k) (W := W) hc.hrem
  have hword := hc.hword
  have hKW : ((rem*W+k+2 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : k < 4^k := Nat.lt_pow_self (by norm_num)
    have h2 : k*k ≤ 4^k*4^k := Nat.mul_le_mul h1.le h1.le
    have h3 : 4^k*4^k = 16^k := by rw [← mul_pow]; norm_num
    have h4 : 4^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
    have h5 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
    have h6 : rem*W ≤ k*k := Nat.mul_le_mul hc.hrem (by omega)
    have h7 : 16^(k+1) = 16*16^k := by rw [pow_succ]; ring
    have h8 : 16^(k+1) ≤ wbWord k Bd := by
      unfold wbWord; nlinarith [Nat.zero_le (2^17*(k+1)), Nat.zero_le (16^(k+1)*Bd)]
    have : rem*W+k+2 ≤ wbWord k Bd := by omega
    exact le_trans (by exact_mod_cast this) hword
  have haw : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) ≤ lim.space := by exact_mod_cast (show a ≤ lim.space by have := hc.hsp; omega)
    omega
  have hW5 := hc.h5
  have hone : (1 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have h2 : 1 ≤ a := by have := hc.hmt; have := hc.hcode 0 (by positivity) 0 (Nat.one_le_two_pow.trans' (by omega)); omega
    have : (1 : ℤ) ≤ a := by exact_mod_cast h2
    omega
  obtain ⟨X, hX⟩ : ∃ X, X = Dj.C*((wbQ k W+1)*(2*k+1)) := ⟨_, rfl⟩
  obtain ⟨Bl, hBl⟩ : ∃ Bl, Bl = wbBall W (rem*W/k) := ⟨_, rfl⟩
  rw [← hX, ← hBl]
  unfold wbCBody
  unfold wbCFr
  d0set (((a+W : ℕ)) : ℤ)
  d0set (((a+2*W+4 : ℕ)) : ℤ)
  have hcapw : ((rem*W/k : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (show W ≤ lim.space by omega)
    have h2 : ((rem*W/k : ℕ) : ℤ) ≤ W := by exact_mod_cast hcapW
    omega
  refine IEnds.seq (30*(rem*W/k)+60) (wbC_cap_iends (lim := lim) (P := P) (d := d) (μ := mem)
    (r := live) (k := k) (W := W) (rem := rem) (mt := mt) (rb := rb) (mul := mul) (b00 := b00)
    (stride := stride) (a := a) (ob := (if opp then 1 else 0)) (t := t) (x11 := 0) (x12 := 0)
    (x13 := ((a+W : ℕ) : ℤ)) (x14 := ((a+2*W+4 : ℕ) : ℤ)) (x15 := 0) (x16 := 0) (x17 := 0) (x18 := 0)
    hk1 hKW) ?_ (by
      simp only [Expr.cost]
      omega)
  rintro ⟨loc1, mem1⟩ r1 ⟨hl1, hm1, hr1⟩
  simp only at hl1 hm1
  subst hl1
  subst mem1 r1
  unfold wbCFr
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have hO0 : wbCOut k W t rem mt rb mul b00 stride a opp mem live 0
      ⟨frame [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rb, mul, b00, stride, a,
        ((rem*W/k : ℕ) : ℤ), 0, ((a+W : ℕ) : ℤ), ((a+2*W+4 : ℕ) : ℤ), 0, 0, 0, ((rem*W : ℕ) : ℤ)], mem⟩ live :=
    ⟨⟨0, 0, ((rem*W : ℕ) : ℤ), by simp [wbCFr, l2wcPre]⟩, fun z _ => rfl, subset_rfl,
      fun j' hj' => absurd hj' (by omega)⟩
  have hc5 : (v 12 <' v 11 +' Light.k 1).cost = 5 := by decide
  have e1 : Bl*(X+200*W+520) = Bl*(X+200*W+510)+10*Bl := by ring
  have e2 : (rem*W/k+1)*(100*W+310) = (rem*W/k+1)*(100*W+306)+4*(rem*W/k+1) := by ring
  refine IEnds.seq (Bl*(X+200*W+510)+(rem*W/k+1)*(100*W+306)+6)
    (IEnds.mono (wbC_whileSum (c := v 12 <' v 11 +' Light.k 1)
      (Q := wbCOut k W t rem mt rb mul b00 stride a opp mem live (rem*W/k+1))
      (wbCOut k W t rem mt rb mul b00 stride a opp mem live) (rem*W/k+1)
      (fun i => W.choose i*(X+200*W+510)+100*W+300) hO0 ?_ ?_) ?_ (fun _ _ h => h)) ?_ ?_
  · intro i σ' r' hi hO
    have hiW : i ≤ W := by omega
    have hv : σ'.loc 12 = i ∧ σ'.loc 11 = ((rem*W/k : ℕ) : ℤ) := by
      obtain ⟨⟨y16, y17, y18, hl⟩, -⟩ := hO
      rw [hl]; simp [wbCFr, frame]
    refine ⟨⟨trivial, by simp only [Expr.Safe, Expr.val, Op.eval, hv.2, abs_le]; refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega⟩, ?_, ⟨trivial, ?_⟩, ?_⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, hv.1, hv.2]
      have : i < rem*W/k+1 := hi
      exact_mod_cast this
    · simp [OracleNativeExpressionReads]
    · have := wbC_outer_iends Dj hJ hSuffix hPivot hStep hc hdep hiW hO
      rw [← hX] at this
      exact this
  · intro σ' r' hO
    have hv : σ'.loc 12 = ((rem*W/k+1 : ℕ) : ℤ) ∧ σ'.loc 11 = ((rem*W/k : ℕ) : ℤ) := by
      obtain ⟨⟨y16, y17, y18, hl⟩, -⟩ := hO
      rw [hl]; simp [wbCFr, frame]
    have hcn : (0 : ℤ) ≤ ((rem*W/k : ℕ) : ℤ) := Nat.cast_nonneg _
    refine ⟨⟨trivial, by
      simp only [Expr.Safe, Expr.val, Op.eval, hv.2, abs_le]
      generalize ((rem*W/k : ℕ) : ℤ) = cc at hcapw hcn ⊢
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> omega⟩, ?_, ⟨trivial, ?_⟩, hO⟩
    · simp only [Cond.Holds, Expr.val, Op.eval, hv.1, hv.2]
      intro h
      have : rem*W/k+1 < rem*W/k+1 := by exact_mod_cast (by push_cast at h ⊢; omega : ((rem*W/k+1 : ℕ) : ℤ) < ((rem*W/k : ℕ) : ℤ) + 1)
      omega
    · simp [OracleNativeExpressionReads]
  · rw [hc5]
    have := wbC_sum_bound W (rem*W/k) (X+200*W+510) (100*W)
    have h3 : Bl = wbBall W (rem*W/k) := hBl
    rw [← h3] at this
    omega
  · rintro ⟨loc', mem'⟩ r' ⟨⟨y16, y17, y18, hl'⟩, hmem', hlive', hdone'⟩
    simp only at hl' hmem' hdone'
    subst hl'
    unfold wbCFr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
    refine ⟨hlive', hmem', fun j hj q hq => hdone' j (by omega) q hq⟩
  · simp only [Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabC10Top` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, C: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbC_ball_ge {W cap : ℕ} (h : cap ≤ W) : cap+1 ≤ wbBall W cap := by
  unfold wbBall l2wcPre
  calc cap+1 = ∑ i ∈ Finset.range (cap+1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (cap+1), W.choose i :=
        Finset.sum_le_sum fun i hi => Nat.choose_pos (by have := Finset.mem_range.mp hi; omega)

theorem wbC_time (Bl cap W Y0 DC : ℕ) (hcap : cap+1 ≤ Bl) (hcapW : cap ≤ W) (hY : W ≤ Y0)
    (hY1 : 1 ≤ Y0) :
    Bl*(DC*Y0+200*W+520)+(cap+1)*(100*W+310)+30*cap+200 ≤ (DC+1400)*(Bl*Y0) := by
  have h1 : (cap+1)*(100*W+310) ≤ Bl*(100*W+310) := Nat.mul_le_mul_right _ hcap
  have h2 : 30*cap+200 ≤ Bl*(30*W+200) := by
    have : 30*W+200 ≤ Bl*(30*W+200) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h3 : 330*W+1030 ≤ 1360*Y0 := by omega
  have h4 : Bl*(330*W+1030) ≤ Bl*(1360*Y0) := Nat.mul_le_mul_left _ h3
  nlinarith

def wbCStr (Dj : WBJ) : WBTD where
  lib := wbCLib Dj
  entry := 0
  C := Dj.C+1400
  depth := Dj.depth+3
  spec := by
    intro base P hInst lim d mem live k W t rem mt rbase mul b00 stride a Bd opp hk h5 ht hrem hmat hmul
      hdat hstr hcode hmt hd1 hd2 hsp hdep hsw hword
    obtain ⟨hb, hs1, hp2, hs3, hJ⟩ := wbCLib_installed Dj hInst
    refine IMeets.of_body hb ?_
    have hc : WBCCtx lim mem live k W t rem mt rbase mul b00 stride a Bd :=
      ⟨hk, h5, ht, hrem, hmat, hmul, hdat, hstr, hcode, hmt, hd1, hd2, hsp, hsw, hword⟩
    have hM := wbC_main_iends (lim := lim) (P := P) (d := d) (opp := opp) Dj hJ hs1 hp2 hs3 hc (by omega)
    have e0 : wbCFr k W (if opp then 1 else 0) t rem mt rbase mul b00 stride a 0 0 0 0 0 0 0 0 =
        [(k : ℤ), W, (if opp then 1 else 0), t, rem, mt, rbase, mul, b00, stride, a] ++ List.replicate 8 0 := by
      simp [wbCFr]
    rw [e0, frame_append_zeros] at hM
    have hY0 : 1 ≤ (wbQ k W+1)*(2*k+1) := by nlinarith [Nat.zero_le (wbQ k W)]
    have hWY : W ≤ (wbQ k W+1)*(2*k+1) := by nlinarith [Nat.zero_le (wbQ k W)]
    have hcapW := wbC_cap_le (k := k) (W := W) hrem
    have hge := wbC_ball_ge hcapW
    refine hM.mono ?_ ?_
    · have := wbC_time (wbBall W (rem*W/k)) (rem*W/k) W ((wbQ k W+1)*(2*k+1)) Dj.C hge hcapW hWY hY0
      calc _ ≤ (Dj.C+1400)*(wbBall W (rem*W/k)*((wbQ k W+1)*(2*k+1))) := this
        _ = _ := by ring
    · rintro σ' r' ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun j hj q hq u hu => h3 j hj q hq u hu⟩

theorem frontierL2WBVO_TD_of_done : type_of% @frontierL2WBVO_TD_of :=
  fun Dj => ⟨wbCStr Dj⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBVO_TD_of_done

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the arithmetic
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem wbb_mix {a b x y X : ℕ} (hx : x < X) (hy : y < X) (h : a*X+x = b*X+y) : a = b ∧ x = y := by
  have hX : 0 < X := by omega
  have e1 : (a*X+x)/X = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt hx, zero_add]
  have e2 : (b*X+y)/X = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt hy, zero_add]
  have hab : a = b := by rw [← e1, ← e2, h]
  subst hab
  exact ⟨rfl, by omega⟩

/-- The cell of `(rank, t, code, deg, c)` in the form the `(t, deg)` call writes. -/
theorem wbb_cell_eq (tbl k cut W rank t code deg c : ℕ) :
    wbCell tbl k cut W rank t code deg c =
      (tbl+(rank*k+t)*4^(2*k)*(cut*2^W)+deg*2^W)+c+(cut*2^W)*code := by
  unfold wbCell l2wbvoIdx
  ring

theorem wbb_cell_inj {tbl k cut W rank t t' code code' deg deg' c c' : ℕ}
    (hc : c < 2^W) (hc' : c' < 2^W) (hd : deg < cut) (hd' : deg' < cut)
    (hcode : code < 4^(2*k)) (hcode' : code' < 4^(2*k))
    (h : wbCell tbl k cut W rank t code deg c = wbCell tbl k cut W rank t' code' deg' c') :
    t = t' ∧ deg = deg' ∧ code = code' ∧ c = c' := by
  unfold wbCell l2wbvoIdx at h
  have h1 : ((((rank*k+t)*4^(2*k)+code)*cut+deg))*2^W+c =
      ((((rank*k+t')*4^(2*k)+code')*cut+deg'))*2^W+c' := by omega
  obtain ⟨h2,h3⟩ := wbb_mix hc hc' h1
  obtain ⟨h4,h5⟩ := wbb_mix hd hd' h2
  obtain ⟨h6,h7⟩ := wbb_mix hcode hcode' h4
  refine ⟨?_,h5,h7,h3⟩
  have : rank*k+t = rank*k+t' := h6
  omega

theorem wbb_cell_lt {tbl k cut W rank t code deg c : ℕ} (ht : t < k) (hc : c < 2^W) (hd : deg < cut)
    (hcode : code < 4^(2*k)) :
    tbl+rank*(k*4^(2*k)*cut*2^W) ≤ wbCell tbl k cut W rank t code deg c ∧
    wbCell tbl k cut W rank t code deg c < tbl+(rank+1)*(k*4^(2*k)*cut*2^W) := by
  unfold wbCell l2wbvoIdx
  have hlow : ((code*cut+deg)*2^W+c) < 4^(2*k)*cut*2^W := by
    have h1 : code*cut+deg+1 ≤ 4^(2*k)*cut := by
      have : (code+1)*cut ≤ 4^(2*k)*cut := Nat.mul_le_mul_right _ hcode
      nlinarith
    have h2 : (code*cut+deg+1)*2^W ≤ 4^(2*k)*cut*2^W := Nat.mul_le_mul_right _ h1
    nlinarith
  have e : ((rank*k+t)*4^(2*k)+code)*cut+deg = (rank*k+t)*(4^(2*k)*cut)+(code*cut+deg) := by ring
  have hX : (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) < tbl*0+(rank+1)*(k*4^(2*k)*cut*2^W) := by
    have h3 : (rank*k+t+1)*(4^(2*k)*cut*2^W) ≤ (rank+1)*(k*4^(2*k)*cut*2^W) := by
      have : rank*k+t+1 ≤ (rank+1)*k := by nlinarith
      calc (rank*k+t+1)*(4^(2*k)*cut*2^W) ≤ ((rank+1)*k)*(4^(2*k)*cut*2^W) :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring
    nlinarith
  constructor
  · have : rank*(k*4^(2*k)*cut*2^W) ≤ (rank*k+t)*(4^(2*k)*cut*2^W) := by
      have : rank*k ≤ rank*k+t := Nat.le_add_right _ _
      calc rank*(k*4^(2*k)*cut*2^W) = (rank*k)*(4^(2*k)*cut*2^W) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    have e2 : (((rank*k+t)*4^(2*k)+code)*cut+deg)*2^W+c =
        (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) := by rw [e]; ring
    omega
  · have e2 : (((rank*k+t)*4^(2*k)+code)*cut+deg)*2^W+c =
        (rank*k+t)*(4^(2*k)*cut*2^W)+((code*cut+deg)*2^W+c) := by rw [e]; ring
    omega

/-- The data cell read by the `(t, deg)` call. -/
theorem wbb_data_eq (rb M mask deg L mul : ℕ) (hmul : mul = 4^M*(2*M+1)) :
    rb+1+mask*(2*M+1)+deg+L*mul = rb+1+((L*4^M+mask)*(2*M+1)+deg) := by
  subst hmul; ring

theorem wbb_data_lt {k M cut mask deg L : ℕ} (hL : L < 12^k) (hmask : mask < 4^M)
    (hd : deg < cut) (hcut : cut ≤ 2*M+1) :
    (L*4^M+mask)*(2*M+1)+deg < 12^k*4^M*(2*M+1) := by
  have h1 : L*4^M+mask+1 ≤ 12^k*4^M := by
    have : (L+1)*4^M ≤ 12^k*4^M := Nat.mul_le_mul_right _ hL
    nlinarith
  have h2 : (L*4^M+mask+1)*(2*M+1) ≤ 12^k*4^M*(2*M+1) := Nat.mul_le_mul_right _ h1
  nlinarith

theorem wbb_mask_succ (cof : ℕ → ℕ) (i : ℕ) :
    wbChMask (i+1) cof = wbChMask i cof+2^cof i := by
  unfold wbChMask; rw [Finset.sum_range_succ]

theorem wbb_mask_mono (cof : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : wbChMask i cof ≤ wbChMask n cof := by
  unfold wbChMask
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbb_cnt_succ (M : ℕ) (cof : ℕ → ℕ) (i : ℕ) :
    wbCntN M (i+1) cof = wbCntN M i cof+(if cof i < M then 1 else 0) := by
  unfold wbCntN
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem wbb_cnt_le (M : ℕ) (cof : ℕ → ℕ) (i : ℕ) : wbCntN M i cof ≤ i := by
  induction i with
  | zero => simp [wbCntN]
  | succ i ih => rw [wbb_cnt_succ]; split_ifs <;> omega

theorem wbb_pow_le (cof : ℕ → ℕ) {i n : ℕ} (h : i < n) : 2^cof i ≤ wbChMask n cof := by
  have := wbb_mask_mono cof (show i+1 ≤ n by omega)
  rw [wbb_mask_succ] at this
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabBLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one channel (B), the mask and count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

macro "fsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [frame_setLocal] <;> simp [-frame, $ts,*]))

section Frame
variable {lim : Limits} {P : Program} {d : ℕ}

/-- A counted loop whose states keep their locals as a list (a copy of `IEnds.forFrame`). -/
theorem wbb_forFrame {l0 : List ℤ} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop}
    (I : ℕ → List ℤ → (ℕ → ℤ) → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 (setLocal l0 i 0) μ0 r0)
    (round : ∀ j l μ r, j < n → frame l i = j → I j l μ r →
      IEnds lim P d body ⟨frame l, μ⟩ r b fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        frame l' i = j ∧ I (j+1) (setLocal l' i ((j : ℤ)+1)) μ' r')
    (done : ∀ l μ r, I n l μ r → Q ⟨frame l, μ⟩ r)
    (bound : ∀ j l μ r, j ≤ n → I j l μ r → hi.Safe lim ⟨frame l, μ⟩ ∧
      hi.val ⟨frame l, μ⟩ = n ∧ OracleNativeExpressionReads ⟨frame l, μ⟩ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) ⟨frame l0, μ0⟩ r0 T Q := by
  refine IEnds.for (fun j σ r => ∃ l μ, σ = ⟨frame l, μ⟩ ∧ I j l μ r) n b
    ⟨_, _, by simp only [update_frame_setLocal], start⟩ ?_ ?_ ?_ hn hT
  · rintro j σ r hj hσ ⟨l, μ, rfl, hI⟩
    refine (round j l μ r hj hσ hI).mono le_rfl ?_
    rintro σ' r' ⟨l', μ', rfl, h1, h2⟩
    exact ⟨h1, _, _, by simp only [update_frame_setLocal], h2⟩
  · rintro σ r - ⟨l, μ, rfl, hI⟩
    exact done l μ r hI
  · rintro j σ r hj - ⟨l, μ, rfl, hI⟩
    exact bound j l μ r hj hI

/-- The doubling loop leaves `v20 = 2^{v19}`. -/
theorem wbb_pow {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (x : ℕ) (hx : frame l 19 = x)
    (hxw : (2:ℤ)^x ≤ lim.word) :
    IEnds lim P d wbChPow ⟨frame l, μ⟩ r (12*x+8) fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      frame l' 20 = 2^x ∧ frame l' 21 = x ∧ ∀ y, y ≠ 20 → y ≠ 21 → frame l' y = frame l y := by
  have hw1 : (1:ℤ) ≤ lim.word := le_trans (one_le_pow₀ (by norm_num)) hxw
  have hxl : (x:ℤ) ≤ lim.word := by
    refine le_trans ?_ hxw
    exact_mod_cast (Nat.lt_two_pow_self).le
  unfold wbChPow
  refine IEnds.seq 2 (Q₁ := fun σ' r' => σ' = ⟨frame (setLocal l 20 1), μ⟩ ∧ r' = r)
    (IEnds.setTo (l := l) 1 ⟨by simpa [Expr.Safe] using hw1, by simp [Expr.val]⟩ (by trivial)
      (by simp [Expr.cost]) ⟨rfl,rfl⟩) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine wbb_forFrame (l0 := setLocal l 20 1) (i := 21) (hi := v 19) (b := 4)
    (fun j l' μ' r'' => frame l' 21 = j ∧ frame l' 20 = 2^j ∧ μ' = μ ∧ r'' = r' ∧
      ∀ y, y ≠ 20 → y ≠ 21 → frame l' y = frame l y) x ?_ ?_ ?_ ?_ hxl ?_
  · refine ⟨by fsimp [], by fsimp [], rfl, rfl, fun y h1 h2 => ?_⟩
    fsimp [h1, h2]
  · rintro j l' μ' r'' hj hc ⟨-, h20, rfl, rfl, hy⟩
    have hj2 : (2:ℤ)^(j+1) ≤ lim.word := le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hxw
    refine IEnds.setTo (l := l') (2^(j+1)) ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost]) ?_
    · have : |frame l' 20 + frame l' 20| ≤ lim.word := by
        rw [h20, ← two_mul, ← pow_succ']
        rw [abs_of_nonneg (by positivity)]; exact hj2
      simpa [Expr.Safe, Expr.val, Op.eval] using this
    · (simp [-frame, Expr.val, Op.eval, h20, pow_succ]) <;> ring
    · refine ⟨setLocal l' 20 (2^(j+1)), μ', rfl, by fsimp [hc], ?_⟩
      refine ⟨by fsimp [], by fsimp [], rfl, rfl, fun y h1 h2 => ?_⟩
      fsimp [h1, h2, hy]
  · rintro l' μ' r'' ⟨h21, h20, rfl, rfl, hy⟩
    exact ⟨l', rfl, rfl, h20, h21, hy⟩
  · rintro j l' μ' r'' hj ⟨-, -, rfl, rfl, hy⟩
    have h19 : frame l' 19 = x := by rw [hy 19 (by norm_num) (by norm_num), hx]
    refine ⟨by simp [Expr.Safe], by simp [-frame, Expr.val, h19], by trivial⟩
  · simp [Expr.cost] <;> omega

/-- The mask and normal count loop. -/
theorem wbb_maskLoop {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} (co nA M : ℕ) (cof : ℕ → ℕ)
    (h1 : frame l 1 = co) (h2 : frame l 2 = nA) (h5 : frame l 5 = M)
    (hco : ∀ i < nA, μ (co+i) = cof i ∧ cof i < 2*M ∧ ((co+i : ℕ) : ℤ) ∈ r)
    (hsp : co+nA ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hmask : wbChMask nA cof < 4^M) (hm4 : ((4^M : ℕ) : ℤ) ≤ lim.word) (hnA : nA ≤ 2*M) :
    IEnds lim P d wbChMaskLoop ⟨frame l, μ⟩ r (nA*(24*M+33)+16)
      fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ frame l' 16 = wbChMask nA cof ∧
        frame l' 17 = wbCntN M nA cof ∧ ∀ y, (y < 16 ∨ 21 < y) → frame l' y = frame l y := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hsw
  have hmw : (wbChMask nA cof : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmask.le) hm4
  have hp2 : ∀ i < nA, (2:ℤ)^(cof i) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast wbb_pow_le cof hi) hmw
  unfold wbChMaskLoop
  refine IEnds.setToThen (l := l) 0 ⟨by simpa [Expr.Safe] using hw0, by simp [Expr.val]⟩ (by trivial)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := setLocal l 16 0) 0 ⟨by simpa [Expr.Safe] using hw0, by simp [Expr.val]⟩
    (by trivial) (by simp [Expr.cost] <;> omega) ?_
  refine wbb_forFrame (l0 := setLocal (setLocal l 16 0) 17 0) (i := 18) (hi := v 2) (b := 24*M+25)
    (fun j l' μ' r'' => frame l' 18 = j ∧ frame l' 16 = wbChMask j cof ∧ frame l' 17 = wbCntN M j cof ∧
      μ' = μ ∧ r'' = r ∧ ∀ y, (y < 16 ∨ 21 < y) → frame l' y = frame l y) nA ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by fsimp [], by fsimp [wbChMask], by fsimp [wbCntN],
      rfl, rfl, fun y hy => ?_⟩
    have n16 : y ≠ 16 := by omega
    have n17 : y ≠ 17 := by omega
    have n18 : y ≠ 18 := by omega
    fsimp [n16, n17, n18]
  · rintro j l1 μ1 r1 hj hc ⟨-, h16, h17, rfl, rfl, hy⟩
    have h1' : frame l1 1 = co := by rw [hy 1 (by omega), h1]
    have h5' : frame l1 5 = M := by rw [hy 5 (by omega), h5]
    obtain ⟨hv, hcM, hrl⟩ := hco j hj
    have hlt : co+j < lim.space := by omega
    have hlt' : ((co:ℤ)+j) < lim.space := by exact_mod_cast hlt
    refine IEnds.setToThen (l := l1) (cof j : ℤ) ⟨?_, ?_⟩ ⟨⟨trivial,trivial⟩, ?_⟩ ?_ ?_
    · simp only [Expr.Safe, Limits.Addr, Expr.val, Op.eval, h1', hc, abs_le, true_and]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [Expr.val, Op.eval, h1', hc]
      rw [toNat_natCast_add_natCast, hv]
    · simp only [Expr.val, h1', hc]
      have := hrl
      push_cast at this
      exact this
    · simp [Expr.cost] <;> omega
    refine IEnds.seq (12*cof j+8) (wbb_pow (l := setLocal l1 19 (cof j)) (cof j)
      (by fsimp []) (hp2 j hj)) ?_ (by simp [Expr.cost] <;> omega)
    rintro σ' r' ⟨l2, rfl, rfl, h20, h21, hy2⟩
    have e2 : ∀ y, (y < 16 ∨ 21 < y) → frame l2 y = frame l y := fun y hy' => by
      rw [hy2 y (by omega) (by omega), frame_setLocal, if_neg (by omega), hy y hy']
    have f16 : frame l2 16 = wbChMask j cof := by
      rw [hy2 16 (by omega) (by omega), frame_setLocal, if_neg (by omega), h16]
    have f17 : frame l2 17 = wbCntN M j cof := by
      rw [hy2 17 (by omega) (by omega), frame_setLocal, if_neg (by omega), h17]
    have f18 : frame l2 18 = j := by
      rw [hy2 18 (by omega) (by omega), frame_setLocal, if_neg (by omega), hc]
    have f19 : frame l2 19 = cof j := by
      rw [hy2 19 (by omega) (by omega)]; fsimp []
    have f5 : frame l2 5 = M := by
      rw [hy2 5 (by omega) (by omega), frame_setLocal, if_neg (by omega), h5']
    have hmj : wbChMask (j+1) cof ≤ wbChMask nA cof := wbb_mask_mono cof (by omega)
    have hmj' : ((wbChMask (j+1) cof : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hmj) hmw
    refine IEnds.setToThen (l := l2) (wbChMask (j+1) cof : ℤ) ⟨?_, ?_⟩ (by trivial) ?_ ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, f16, h20, true_and]
      have hsum : ((wbChMask j cof : ℕ) : ℤ)+2^cof j = ((wbChMask (j+1) cof : ℕ) : ℤ) := by
        rw [wbb_mask_succ]; push_cast; ring
      rw [hsum, abs_of_nonneg (by positivity)]
      exact hmj'
    · simp only [Expr.val, Op.eval, f16, h20]
      rw [wbb_mask_succ]; push_cast; ring
    · simp [Expr.cost] <;> omega
    · have post : ∀ l3 : List ℤ, frame l3 16 = wbChMask (j+1) cof → frame l3 17 = wbCntN M (j+1) cof →
          frame l3 18 = j → (∀ y, (y < 16 ∨ 21 < y) → frame l3 y = frame l y) →
          ∃ l' μ', (⟨frame l3, μ1⟩ : State) = ⟨frame l', μ'⟩ ∧ frame l' 18 = j ∧
            (frame (setLocal l' 18 ((j:ℤ)+1)) 18 = ((j+1 : ℕ) : ℤ) ∧
             frame (setLocal l' 18 ((j:ℤ)+1)) 16 = wbChMask (j+1) cof ∧
             frame (setLocal l' 18 ((j:ℤ)+1)) 17 = wbCntN M (j+1) cof ∧ μ' = μ1 ∧ r' = r' ∧
             ∀ y, (y < 16 ∨ 21 < y) → frame (setLocal l' 18 ((j:ℤ)+1)) y = frame l y) := by
        intro l3 a b c e
        refine ⟨l3, μ1, rfl, c, by fsimp [], by fsimp [a],
          by fsimp [b], rfl, rfl, fun y hy' => ?_⟩
        have n18 : y ≠ 18 := by omega
        fsimp [n18, e y hy']
      have f19' : frame (setLocal l2 16 (wbChMask (j+1) cof)) 19 = cof j := by
        fsimp [f19]
      have f5' : frame (setLocal l2 16 (wbChMask (j+1) cof)) 5 = M := by
        fsimp [f5]
      refine IEnds.ite ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ (fun hcnd => ?_) (fun hcnd => ?_)
        (by simp [Cond.cost]; omega)
      · have hlt : cof j < M := by
          simp only [Cond.Holds, Expr.val, f19', f5'] at hcnd
          exact_mod_cast hcnd
        have hcn : wbCntN M (j+1) cof = wbCntN M j cof+1 := by rw [wbb_cnt_succ, if_pos hlt]
        have hcl : wbCntN M (j+1) cof ≤ nA := (wbb_cnt_le M cof (j+1)).trans (by omega)
        have hnw : (nA:ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show nA ≤ lim.space by omega)) hsw
        refine IEnds.setTo (l := setLocal l2 16 (wbChMask (j+1) cof)) (wbCntN M (j+1) cof : ℤ)
          ⟨?_, ?_⟩ (by trivial) (by simp [Expr.cost] <;> omega) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, true_and]
          have : frame (setLocal l2 16 (wbChMask (j+1) cof)) 17 = wbCntN M j cof := by
            fsimp [f17]
          rw [this, abs_of_nonneg (by positivity)]
          push_cast
          have : ((wbCntN M j cof : ℕ) : ℤ)+1 ≤ nA := by exact_mod_cast hcn ▸ hcl
          omega
        · simp only [Expr.val, Op.eval]
          have : frame (setLocal l2 16 (wbChMask (j+1) cof)) 17 = wbCntN M j cof := by
            fsimp [f17]
          rw [this, hcn]; push_cast; ring
        · refine post _ ?_ ?_ ?_ ?_
          · fsimp []
          · fsimp []
          · fsimp [f18]
          · intro y hy'
            have n16 : y ≠ 16 := by omega
            have n17 : y ≠ 17 := by omega
            have n18 : y ≠ 18 := by omega
            fsimp [n16, n17, n18, e2 y hy']
      · have hlt : ¬ cof j < M := by
          intro h
          apply hcnd
          simp only [Cond.Holds, Expr.val, f19', f5']
          exact_mod_cast h
        have hcn : wbCntN M (j+1) cof = wbCntN M j cof := by rw [wbb_cnt_succ, if_neg hlt]; rfl
        refine IEnds.skip (post _ ?_ ?_ ?_ ?_)
        · fsimp []
        · fsimp [f17, hcn]
        · fsimp [f18]
        · intro y hy'
          have n16 : y ≠ 16 := by omega
          have n17 : y ≠ 17 := by omega
          have n18 : y ≠ 18 := by omega
          fsimp [n16, n17, n18, e2 y hy']
  · rintro l' μ' r'' ⟨h18, h16, h17, rfl, rfl, hy⟩
    exact ⟨l', rfl, rfl, h16, h17, hy⟩
  · rintro j l' μ' r'' hj ⟨-, -, -, rfl, rfl, hy⟩
    have h2' : frame l' 2 = nA := by rw [hy 2 (by omega), h2]
    exact ⟨by simp [Expr.Safe], by simp [-frame, Expr.val, h2'], by trivial⟩
  · exact le_trans (by exact_mod_cast (show nA ≤ lim.space by omega)) hsw
  · simp only [Expr.cost]
    have e : nA*(1+(24*M+25)+7) = nA*(24*M+33) := by ring
    omega

end Frame

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecOuterTabA1Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: pure register loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A loop that only changes registers: the state before round `i` is `frame (F i)`. -/
theorem wbA1_regLoop {c : Cond} {s : Stmt} {μ : ℕ → ℤ} {r : Set ℤ} (F : ℕ → List ℤ) (n b : ℕ)
    (hc : ∀ i < n, c.Safe lim ⟨frame (F i), μ⟩ ∧ c.Holds ⟨frame (F i), μ⟩ ∧
      OracleNativeConditionReads ⟨frame (F i), μ⟩ r c)
    (hs : ∀ i < n, IEnds lim P d s ⟨frame (F i), μ⟩ r b
      (fun σ' r' => σ' = ⟨frame (F (i+1)), μ⟩ ∧ r' = r))
    (hn : c.Safe lim ⟨frame (F n), μ⟩ ∧ ¬ c.Holds ⟨frame (F n), μ⟩ ∧
      OracleNativeConditionReads ⟨frame (F n), μ⟩ r c) :
    IEnds lim P d (.while c s) ⟨frame (F 0), μ⟩ r (n*(c.cost+1+b)+(c.cost+1))
      (fun σ' r' => σ' = ⟨frame (F n), μ⟩ ∧ r' = r) := by
  refine IEnds.while (fun i σ r' => σ = ⟨frame (F i), μ⟩ ∧ r' = r) n b ⟨rfl, rfl⟩ ?_ ?_
  · rintro i σ r' hi ⟨rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hc i hi
    exact ⟨h1, h2, h3, (hs i hi).mono le_rfl (fun _ _ h => h)⟩
  · rintro σ r' ⟨rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hn
    exact ⟨h1, h2, h3, rfl, rfl⟩

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py
