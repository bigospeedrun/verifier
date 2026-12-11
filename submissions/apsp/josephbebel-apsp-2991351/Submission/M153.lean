import Submission.M131
import Submission.M134
import Submission.M135
import Submission.M136
import Submission.M138
import Submission.M140
import Submission.M141
import Submission.M142
import Submission.M146
import Submission.M147
import Submission.M149
import Submission.M150
import Submission.M151
import Submission.M152
import Submission.M154
import Submission.M157
import Submission.M4
import Submission.M6
import Submission.M64
import Submission.M75
import Submission.M86
import Submission.M88
import Submission.M92
import Submission.M93
import Submission.M96
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_EmitHeaderRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: one round of the walk

`l2wehRound_done` proves `l2wehRound_iends`: the round for job `j = t-1-i` writes the 20 spec
words `l2weSpecWords` of job `j` at `spc+20j`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The arena constants lie below the span. -/
theorem l2weh_span_ge (d : ℕ) : l2wehMeta ≤ l2weSpan d ∧ l2wAction.rows ≤ l2weSpan d ∧
    l2wAction.inner ≤ l2weSpan d ∧ l2wAction.cols ≤ l2weSpan d ∧ l2wAction.rank ≤ l2weSpan d := by
  obtain ⟨hL,hRt,hO,-⟩ := l2we_pos
  have hin : 0 < l2wAction.inner := by
    unfold l2weL at hL; rcases Nat.eq_zero_or_pos l2wAction.inner with h|h
    · rw [h] at hL; simp at hL
    · exact h
  have hro : 0 < l2wAction.rows := by
    unfold l2weL at hL; rcases Nat.eq_zero_or_pos l2wAction.rows with h|h
    · rw [h] at hL; simp at hL
    · exact h
  have h1 : l2wAction.rows ≤ l2weL := Nat.le_mul_of_pos_right _ hin
  have h2 : l2wAction.inner ≤ l2weL := Nat.le_mul_of_pos_left _ hro
  have h3 : l2wAction.cols ≤ l2weRt := Nat.le_mul_of_pos_left _ hin
  have h4 : l2wAction.rank = l2weK := rfl
  rw [l2we_span_eq]
  unfold l2weC0 l2weC1 l2wehMeta
  omega

/-- The arena metadata of an arena at `st`. -/
theorem l2weh_meta (st d : ℕ) : (l2weArena st d).metadata.start = st+l2wehMeta := by
  simp only [l2weArena,SelectorTileArena.metadata,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth,SelectorTileArena.outWidth,l2wehMeta,l2weK,l2weL,l2weRt,l2weO]
  ring

/-- The spec words of job `j`, in the form the round computes them. -/
theorem l2weh_specW_eq {Mm kk : ℕ} (c : L2welCfg Mm kk) (j : ℕ) (hj : j < c.t)
    (hst : c.startF j < kk) :
    c.specW j = [((c.base+11*j : ℕ) : ℤ),((c.stF c.w j+l2wehMeta : ℕ) : ℤ),
      ((c.P0+c.accF c.w j : ℕ) : ℤ),((c.base+11*c.t+c.startF j*c.width : ℕ) : ℤ),((0 : ℕ) : ℤ),
      ((l2weR c.D j : ℕ) : ℤ),((l2weR c.D j+c.nrF j*c.ncF j : ℕ) : ℤ),((c.nrF j*c.ncF j : ℕ) : ℤ),
      ((l2weDiv (c.depF j) : ℕ) : ℤ),((l2weBits c.w (c.depF j) : ℕ) : ℤ),
      ((c.P0+c.accF c.w j+c.nrF j*c.ncF j+6 : ℕ) : ℤ),((c.P0+c.accF c.w j+c.nrF j*c.ncF j : ℕ) : ℤ),
      ((c.stF c.w j : ℕ) : ℤ),((c.depF j : ℕ) : ℤ),((l2wAction.rows : ℕ) : ℤ),
      ((l2wAction.inner : ℕ) : ℤ),((l2wAction.cols : ℕ) : ℤ),((l2wAction.rank : ℕ) : ℤ),((0 : ℕ) : ℤ),
      ((c.stage : ℕ) : ℤ)] := by
  have hjD : j < c.D.length := hj
  have e1 : c.D[j]? = some c.D[j] := List.getElem?_eq_getElem hjD
  have hstart : c.startF j = c.D[j].grp.start := by
    unfold L2welCfg.startF; rw [l2wel_getD_map _ _ _ hjD]
  have hP : l2weP c.w c.width c.D j = c.P0+c.accF c.w j := by
    unfold l2weP l2weBank l2weBase l2weStage L2welCfg.P0 L2welCfg.base L2welCfg.accF L2welCfg.sigma
    rfl
  have hc : l2weCnt c.D[j] = c.nrF j*c.ncF j := by
    unfold L2welCfg.nrF L2welCfg.ncF l2welNr l2welNc
    rw [l2wel_getD_map _ _ _ hjD,l2wel_getD_map _ _ _ hjD]; rfl
  have hd : c.D[j].depth = c.depF j := by
    unfold L2welCfg.depF; rw [l2wel_getD_map _ _ _ hjD]
  have hSt : l2weSt c.w c.width c.D j c.D[j] = c.stF c.w j := by
    unfold l2weSt L2welCfg.stF; rw [hP,hc,hd]
  unfold L2welCfg.specW
  rw [e1]
  simp only [Option.map_some,Option.getD_some,l2weSpecWords,List.cons_append,List.nil_append]
  rw [hSt,l2weh_meta,hP,hc,hd,← hstart,Nat.mod_eq_of_lt hst]
  rfl

set_option maxHeartbeats 40000000 in
/-- (round) One round of the header walk. -/
theorem l2wehRound_done : type_of% @l2wehRound_iends := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb3 hd F H hsp i hi s0 r h32 hI
  obtain ⟨hR,h31,h46,h47,hl0,hm0,hjobs⟩ := hI
  have hR' := hR
  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := hR'
  obtain ⟨j, hjd⟩ : ∃ j, j = c.t-1-i := ⟨_, rfl⟩
  rw [← hjd]
  have hj : j < c.t := by omega
  have hti : c.t-i = j+1 := by omega
  have htj : c.t-(i+1) = j := by omega
  have h31' : s0.loc 31 = ((c.accF c.w j : ℕ) : ℤ) := by rw [h31,hti]; try rfl
  have h47' : s0.loc 47 = ((((c.D.drop (j+1)).map l2weCnt).sum : ℕ) : ℤ) := by rw [h47,hti]
  rw [hti] at hjobs
  have EC : ∀ {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ}, ESR lim σ r e z → z = z' →
      ESR lim σ r e z' := fun h e => e ▸ h
  have hsw := F.sw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx hsw
  have WH (x : ℕ) (hx : x ≤ c.P0+(c.D.map (l2weBlk c.w)).sum) : (x : ℤ) ≤ lim.word :=
    l2we_wle hx F.wTop
  have hW0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) (W 0 (by first | omega_lite | omega))
  have hL : c.L = c.fr+c.copies+5+4*c.t := c.L_eq
  have hG : c.G = c.fr+c.copies+1 := rfl
  have hS2 : c.src2 = c.G+4 := rfl
  have hS : l2wehS = 20 := rfl
  have hsp' : c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ lim.space := hsp
  have hSj : l2wehS*j+l2wehS ≤ l2wehS*c.t := by
    calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
      _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ hj
  have htab := F.htab
  have htab8 : c.tab+8*j+6 ≤ c.fr := by omega
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := F.row j hj
  have hstart := H.start j hj
  have hgp : E.gp j+9 ≤ c.fr := hstart.2.2.1
  have hstk : c.startF j < kk := hstart.2.2.2
  have hcnt := c.cnt_le_sigma j hj
  have hacc := c.acc_le c.w j hj
  have hct := c.cnt_drop j hj
  have hbd := c.blk_drop c.w j hj
  have hFsp := F.hsp
  have hTW : (c.t : ℤ) ≤ lim.word := W _ (by first | omega_lite | omega)
  have hP0 : c.P0 = c.base+11*c.t+kk*c.width := rfl
  have hbase : c.base = 128+2*c.sigma+c.width := rfl
  have hstage : c.stage = 128+2*c.sigma := rfl
  have hstF : c.stF c.w j = c.P0+c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j) := rfl
  have hspan := l2weh_span_ge (c.depF j)
  have hswk : c.startF j*c.width ≤ kk*c.width := Nat.mul_le_mul_right _ hstk.le
  have hsw3 : c.startF j*c.width ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by omega
  have htd : ((c.D.take j).map l2weCnt).sum+((c.D.drop j).map l2weCnt).sum = c.sigma := by
    rw [List.map_take,List.map_drop,List.sum_take_add_sum_drop]; rfl
  have hRle : l2weR c.D j+c.nrF j*c.ncF j ≤ c.stage := by unfold l2weR; omega
  have hRv : (c.stage : ℤ)-((2*(((c.D.drop (j+1)).map l2weCnt).sum+c.nrF j*c.ncF j) : ℕ) : ℤ) =
      ((l2weR c.D j : ℕ) : ℤ) := by unfold l2weR; omega
  have hblk : ((c.accF c.w j+c.nrF j*c.ncF j+6+l2weBits c.w (c.depF j)+l2weSpan (c.depF j) : ℕ) : ℤ) =
      ((((c.D.drop j).map (l2weBlk c.w)).sum : ℕ) : ℤ) := by rw [hbd]; push_cast; ring
  have hSL : c.L+2*c.sigma+8 ≤ lim.space := hFsp
  unfold l2wehRound l2wehRoundTime
  -- registers
  refine IEnds.setG (x := 33) (show ESR lim s0 _ _ ((j : ℕ) : ℤ) from EC (ESR.sub (ESR.sub (ESR.var R8) (ESR.const (W 1 (by first | omega_lite | omega))) (by rw [abs_le]; constructor <;> omega)) (ESR.var h32) (by rw [abs_le]; constructor <;> omega)) (by first | omega_lite | omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s1 v1 f1 m1 => ?_
  refine IEnds.setG (x := 25) (show ESR lim s1 _ _ ((c.tab+8*j : ℕ) : ℤ) from ESR.addN (ESR.var (show s1.loc 7 = (c.tab : ℤ) by rw [f1 7 (by norm_num)]; exact R7)) (ESR.mulN (ESR.const (W 8 (by first | omega_lite | omega))) (ESR.var v1) (W _ (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s2 v2 f2 m2 => ?_
  refine IEnds.setG (x := 35) (show ESR lim s2 _ _ ((c.nrF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var v2) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s2.mem (c.tab+8*j+1) = ((c.nrF j : ℕ) : ℤ) by rw [m2, m1, hm0 (c.tab+8*j+1) (Or.inl (by first | omega_lite | omega))]; exact w1)
      (hl0 (F.rowL j hj 1 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s3 v3 f3 m3 => ?_
  refine IEnds.setG (x := 37) (show ESR lim s3 _ _ ((c.ncF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s3.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f3 25 (by norm_num)]; exact v2)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s3.mem (c.tab+8*j+3) = ((c.ncF j : ℕ) : ℤ) by rw [m3, m2, m1, hm0 (c.tab+8*j+3) (Or.inl (by first | omega_lite | omega))]; exact w3)
      (hl0 (F.rowL j hj 3 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s4 v4 f4 m4 => ?_
  refine IEnds.setG (x := 38) (show ESR lim s4 _ _ ((c.depF j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s4.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f4 25 (by norm_num), f3 25 (by norm_num)]; exact v2)) (ESR.const (W 4 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s4.mem (c.tab+8*j+4) = ((c.depF j : ℕ) : ℤ) by rw [m4, m3, m2, m1, hm0 (c.tab+8*j+4) (Or.inl (by first | omega_lite | omega))]; exact w4)
      (hl0 (F.rowL j hj 4 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s5 v5 f5 m5 => ?_
  refine IEnds.setG (x := 39) (show ESR lim s5 _ _ ((E.gp j : ℕ) : ℤ) from ESR.load (ESR.addN (ESR.var (show s5.loc 25 = ((c.tab+8*j : ℕ) : ℤ) by rw [f5 25 (by norm_num), f4 25 (by norm_num), f3 25 (by norm_num)]; exact v2)) (ESR.const (W 5 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
      (show s5.mem (c.tab+8*j+5) = ((E.gp j : ℕ) : ℤ) by rw [m5, m4, m3, m2, m1, hm0 (c.tab+8*j+5) (Or.inl (by first | omega_lite | omega))]; exact w5)
      (hl0 (F.rowL j hj 5 (by norm_num))))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s6 v6 f6 m6 => ?_
  refine IEnds.setG (x := 40) (show ESR lim s6 _ _ ((c.nrF j*c.ncF j : ℕ) : ℤ) from ESR.mulN (ESR.var (show s6.loc 35 = ((c.nrF j : ℕ) : ℤ) by rw [f6 35 (by norm_num), f5 35 (by norm_num), f4 35 (by norm_num)]; exact v3)) (ESR.var (show s6.loc 37 = ((c.ncF j : ℕ) : ℤ) by rw [f6 37 (by norm_num), f5 37 (by norm_num)]; exact v4)) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s7 v7 f7 m7 => ?_
  refine IEnds.callG (x := 41) (l2weGeo_imeets (d := d+1) (μ := s7.mem) (r := r) hb1 hb3 (F.wGeo j hj)
    (by first | omega_lite | omega) hsw hd)
    (List.Forall₂.cons (ESR.var (show s7.loc 6 = (c.w : ℤ) by rw [f7 6 (by norm_num), f6 6 (by norm_num), f5 6 (by norm_num), f4 6 (by norm_num), f3 6 (by norm_num), f2 6 (by norm_num), f1 6 (by norm_num)]; exact R6)) (List.Forall₂.cons (ESR.var (show s7.loc 38 = ((c.depF j : ℕ) : ℤ) by rw [f7 38 (by norm_num), f6 38 (by norm_num)]; exact v5)) (List.Forall₂.cons (ESR.var (show s7.loc 26 = (c.G : ℤ) by rw [f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) List.Forall₂.nil)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
    fun ret μ' rc ⟨⟨G0,G1,G2,G3,gso⟩,rsub,gl⟩ s8 v8 f8 m8 => ?_
  have G1' : μ' (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) := by
    rw [G1]; unfold l2weBits; have := F.bits j hj; omega
  have lG (q : ℕ) (hq : q < 4) : ((c.G+q : ℕ) : ℤ) ∈ rc := gl q hq
  have lr (z : ℤ) (hz : z ∈ r) : z ∈ rc := rsub hz
  refine IEnds.setG (x := 42) (show ESR lim s8 _ _ ((c.P0+c.accF c.w j : ℕ) : ℤ) from ESR.addN (ESR.var (show s8.loc 30 = (c.P0 : ℤ) by rw [f8 30 (by norm_num), f7 30 (by norm_num), f6 30 (by norm_num), f5 30 (by norm_num), f4 30 (by norm_num), f3 30 (by norm_num), f2 30 (by norm_num), f1 30 (by norm_num)]; exact R30)) (ESR.var (show s8.loc 31 = ((c.accF c.w j : ℕ) : ℤ) by rw [f8 31 (by norm_num), f7 31 (by norm_num), f6 31 (by norm_num), f5 31 (by norm_num), f4 31 (by norm_num), f3 31 (by norm_num), f2 31 (by norm_num), f1 31 (by norm_num)]; exact h31')) (WH _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s9 v9 f9 m9 => ?_
  refine IEnds.setG (x := 43) (show ESR lim s9 _ _ ((c.stF c.w j : ℕ) : ℤ) from ESR.addN (ESR.addN (ESR.addN (ESR.var v9) (ESR.var (show s9.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
      (ESR.load (ESR.addN (ESR.var (show s9.loc 26 = (c.G : ℤ) by rw [f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s9.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m9, m8]; exact G1') (lG 1 (by norm_num)))
      (WH _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s10 v10 f10 m10 => ?_
  refine IEnds.setG (x := 47) (show ESR lim s10 _ _ ((((c.D.drop (j+1)).map l2weCnt).sum+c.nrF j*c.ncF j : ℕ) : ℤ) from ESR.addN (ESR.var (show s10.loc 47 = ((((c.D.drop (j+1)).map l2weCnt).sum : ℕ) : ℤ) by rw [f10 47 (by norm_num), f9 47 (by norm_num), f8 47 (by norm_num), f7 47 (by norm_num), f6 47 (by norm_num), f5 47 (by norm_num), f4 47 (by norm_num), f3 47 (by norm_num), f2 47 (by norm_num), f1 47 (by norm_num)]; exact h47')) (ESR.var (show s10.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s11 v11 f11 m11 => ?_
  refine IEnds.setG (x := 48) (show ESR lim s11 _ _ ((l2weR c.D j : ℕ) : ℤ) from EC (ESR.sub (ESR.var (show s11.loc 46 = (c.stage : ℤ) by rw [f11 46 (by norm_num), f10 46 (by norm_num), f9 46 (by norm_num), f8 46 (by norm_num), f7 46 (by norm_num), f6 46 (by norm_num), f5 46 (by norm_num), f4 46 (by norm_num), f3 46 (by norm_num), f2 46 (by norm_num), f1 46 (by norm_num)]; exact h46)) (ESR.mulN (ESR.const (W 2 (by first | omega_lite | omega))) (ESR.var v11) (W _ (by first | omega_lite | omega))) (by rw [hRv]; exact abs_le.mpr ⟨by omega, WH _ (by first | omega_lite | omega)⟩)) hRv)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s12 v12 f12 m12 => ?_
  refine IEnds.setG (x := 44) (show ESR lim s12 _ _ ((c.src2+l2wehS*j : ℕ) : ℤ) from ESR.addN (ESR.var (show s12.loc 27 = (c.src2 : ℤ) by rw [f12 27 (by norm_num), f11 27 (by norm_num), f10 27 (by norm_num), f9 27 (by norm_num), f8 27 (by norm_num), f7 27 (by norm_num), f6 27 (by norm_num), f5 27 (by norm_num), f4 27 (by norm_num), f3 27 (by norm_num), f2 27 (by norm_num), f1 27 (by norm_num)]; exact R27)) (ESR.mulN (ESR.const (W l2wehS (by first | omega_lite | omega))) (ESR.var (show s12.loc 33 = ((j : ℕ) : ℤ) by rw [f12 33 (by norm_num), f11 33 (by norm_num), f10 33 (by norm_num), f9 33 (by norm_num), f8 33 (by norm_num), f7 33 (by norm_num), f6 33 (by norm_num), f5 33 (by norm_num), f4 33 (by norm_num), f3 33 (by norm_num), f2 33 (by norm_num)]; exact v1)) (W _ (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s13 v13 f13 m13 => ?_
  -- the spec words
  refine IEnds.storeG (b := c.src2+l2wehS*j) (ESR.var v13)
    (ESR.addN (ESR.var (show s13.loc 29 = (c.base : ℤ) by rw [f13 29 (by norm_num), f12 29 (by norm_num), f11 29 (by norm_num), f10 29 (by norm_num), f9 29 (by norm_num), f8 29 (by norm_num), f7 29 (by norm_num), f6 29 (by norm_num), f5 29 (by norm_num), f4 29 (by norm_num), f3 29 (by norm_num), f2 29 (by norm_num), f1 29 (by norm_num)]; exact R29)) (ESR.mulN (ESR.const (W 11 (by first | omega_lite | omega))) (ESR.var (show s13.loc 33 = ((j : ℕ) : ℤ) by rw [f13 33 (by norm_num), f12 33 (by norm_num), f11 33 (by norm_num), f10 33 (by norm_num), f9 33 (by norm_num), f8 33 (by norm_num), f7 33 (by norm_num), f6 33 (by norm_num), f5 33 (by norm_num), f4 33 (by norm_num), f3 33 (by norm_num), f2 33 (by norm_num)]; exact v1)) (WH _ (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s14 f14 v14 m14 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+1) (ESR.addN (ESR.var (show s14.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f14]; exact v13)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s14.loc 43 = ((c.stF c.w j : ℕ) : ℤ) by rw [f14, f13 43 (by norm_num), f12 43 (by norm_num), f11 43 (by norm_num)]; exact v10)) (ESR.const (WH l2wehMeta (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s15 f15 v15 m15 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+2) (ESR.addN (ESR.var (show s15.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f15, f14]; exact v13)) (ESR.const (W 2 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s15.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s16 f16 v16 m16 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+3) (ESR.addN (ESR.var (show s16.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f16, f15, f14]; exact v13)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.addN (ESR.var (show s16.loc 29 = (c.base : ℤ) by rw [f16, f15, f14, f13 29 (by norm_num), f12 29 (by norm_num), f11 29 (by norm_num), f10 29 (by norm_num), f9 29 (by norm_num), f8 29 (by norm_num), f7 29 (by norm_num), f6 29 (by norm_num), f5 29 (by norm_num), f4 29 (by norm_num), f3 29 (by norm_num), f2 29 (by norm_num), f1 29 (by norm_num)]; exact R29)) (ESR.mulN (ESR.const (W 11 (by first | omega_lite | omega))) (ESR.var (show s16.loc 8 = (c.t : ℤ) by rw [f16, f15, f14, f13 8 (by norm_num), f12 8 (by norm_num), f11 8 (by norm_num), f10 8 (by norm_num), f9 8 (by norm_num), f8 8 (by norm_num), f7 8 (by norm_num), f6 8 (by norm_num), f5 8 (by norm_num), f4 8 (by norm_num), f3 8 (by norm_num), f2 8 (by norm_num), f1 8 (by norm_num)]; exact R8)) (WH _ (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
      (ESR.mulN (ESR.load (ESR.addN (ESR.var (show s16.loc 39 = ((E.gp j : ℕ) : ℤ) by rw [f16, f15, f14, f13 39 (by norm_num), f12 39 (by norm_num), f11 39 (by norm_num), f10 39 (by norm_num), f9 39 (by norm_num), f8 39 (by norm_num), f7 39 (by norm_num)]; exact v6)) (ESR.const (W 8 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s16.mem (E.gp j+8) = ((c.startF j : ℕ) : ℤ) by rw [m16 (E.gp j+8) (by first | omega_lite | omega), m15 (E.gp j+8) (by first | omega_lite | omega), m14 (E.gp j+8) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (E.gp j+8) (Or.inl (by first | omega_lite | omega)), m7, m6, m5, m4, m3, m2, m1, hm0 (E.gp j+8) (Or.inl (by first | omega_lite | omega))]; exact hstart.1) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hl0 hstart.2.1))))))
        (ESR.var (show s16.loc 22 = (c.width : ℤ) by rw [f16, f15, f14, f13 22 (by norm_num), f12 22 (by norm_num), f11 22 (by norm_num), f10 22 (by norm_num), f9 22 (by norm_num), f8 22 (by norm_num), f7 22 (by norm_num), f6 22 (by norm_num), f5 22 (by norm_num), f4 22 (by norm_num), f3 22 (by norm_num), f2 22 (by norm_num), f1 22 (by norm_num)]; exact R22)) (WH _ hsw3)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s17 f17 v17 m17 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+4) (ESR.addN (ESR.var (show s17.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f17, f16, f15, f14]; exact v13)) (ESR.const (W 4 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (W 0 (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s18 f18 v18 m18 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+5) (ESR.addN (ESR.var (show s18.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 5 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s18.loc 48 = ((l2weR c.D j : ℕ) : ℤ) by rw [f18, f17, f16, f15, f14, f13 48 (by norm_num)]; exact v12)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s19 f19 v19 m19 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+6) (ESR.addN (ESR.var (show s19.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 6 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s19.loc 48 = ((l2weR c.D j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14, f13 48 (by norm_num)]; exact v12)) (ESR.var (show s19.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s20 f20 v20 m20 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+7) (ESR.addN (ESR.var (show s20.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 7 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s20.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s21 f21 v21 m21 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+8) (ESR.addN (ESR.var (show s21.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 8 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.load (ESR.addN (ESR.var (show s21.loc 26 = (c.G : ℤ) by rw [f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 3 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s21.mem (c.G+3) = ((l2weDiv (c.depF j) : ℕ) : ℤ) by rw [m21 (c.G+3) (by first | omega_lite | omega), m20 (c.G+3) (by first | omega_lite | omega), m19 (c.G+3) (by first | omega_lite | omega), m18 (c.G+3) (by first | omega_lite | omega), m17 (c.G+3) (by first | omega_lite | omega), m16 (c.G+3) (by first | omega_lite | omega), m15 (c.G+3) (by first | omega_lite | omega), m14 (c.G+3) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G3) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 3 (by norm_num)))))))))))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s22 f22 v22 m22 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+9) (ESR.addN (ESR.var (show s22.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 9 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.load (ESR.addN (ESR.var (show s22.loc 26 = (c.G : ℤ) by rw [f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (show s22.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m22 (c.G+1) (by first | omega_lite | omega), m21 (c.G+1) (by first | omega_lite | omega), m20 (c.G+1) (by first | omega_lite | omega), m19 (c.G+1) (by first | omega_lite | omega), m18 (c.G+1) (by first | omega_lite | omega), m17 (c.G+1) (by first | omega_lite | omega), m16 (c.G+1) (by first | omega_lite | omega), m15 (c.G+1) (by first | omega_lite | omega), m14 (c.G+1) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G1') (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 1 (by norm_num))))))))))))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s23 f23 v23 m23 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+10) (ESR.addN (ESR.var (show s23.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 10 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.addN (ESR.var (show s23.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)) (ESR.var (show s23.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega))) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s24 f24 v24 m24 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+11) (ESR.addN (ESR.var (show s24.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 11 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.addN (ESR.var (show s24.loc 42 = ((c.P0+c.accF c.w j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 42 (by norm_num), f12 42 (by norm_num), f11 42 (by norm_num), f10 42 (by norm_num)]; exact v9)) (ESR.var (show s24.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s25 f25 v25 m25 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+12) (ESR.addN (ESR.var (show s25.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 12 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s25.loc 43 = ((c.stF c.w j : ℕ) : ℤ) by rw [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 43 (by norm_num), f12 43 (by norm_num), f11 43 (by norm_num)]; exact v10)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s26 f26 v26 m26 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+13) (ESR.addN (ESR.var (show s26.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 13 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s26.loc 38 = ((c.depF j : ℕ) : ℤ) by rw [f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 38 (by norm_num), f12 38 (by norm_num), f11 38 (by norm_num), f10 38 (by norm_num), f9 38 (by norm_num), f8 38 (by norm_num), f7 38 (by norm_num), f6 38 (by norm_num)]; exact v5)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s27 f27 v27 m27 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+14) (ESR.addN (ESR.var (show s27.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 14 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.rows (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s28 f28 v28 m28 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+15) (ESR.addN (ESR.var (show s28.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 15 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.inner (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s29 f29 v29 m29 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+16) (ESR.addN (ESR.var (show s29.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 16 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.cols (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s30 f30 v30 m30 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+17) (ESR.addN (ESR.var (show s30.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 17 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (WH l2wAction.rank (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s31 f31 v31 m31 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+18) (ESR.addN (ESR.var (show s31.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 18 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    (ESR.const (W 0 (by first | omega_lite | omega)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s32 f32 v32 m32 => ?_
  refine IEnds.storeG (b := c.src2+l2wehS*j+19) (ESR.addN (ESR.var (show s32.loc 44 = ((c.src2+l2wehS*j : ℕ) : ℤ) by rw [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; exact v13)) (ESR.const (W 19 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega)))
    ((ESR.var (show s32.loc 46 = (c.stage : ℤ) by rw [f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 46 (by norm_num), f12 46 (by norm_num), f11 46 (by norm_num), f10 46 (by norm_num), f9 46 (by norm_num), f8 46 (by norm_num), f7 46 (by norm_num), f6 46 (by norm_num), f5 46 (by norm_num), f4 46 (by norm_num), f3 46 (by norm_num), f2 46 (by norm_num), f1 46 (by norm_num)]; exact h46)))
    (by first | omega_lite | omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s33 f33 v33 m33 => ?_
  refine IEnds.l2vsSetL (x := 31) (show ESR lim s33 _ _ ((((c.D.drop j).map (l2weBlk c.w)).sum : ℕ) : ℤ) from
    EC (ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (show s33.loc 31 = ((c.accF c.w j : ℕ) : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 31 (by norm_num), f12 31 (by norm_num), f11 31 (by norm_num), f10 31 (by norm_num), f9 31 (by norm_num), f8 31 (by norm_num), f7 31 (by norm_num), f6 31 (by norm_num), f5 31 (by norm_num), f4 31 (by norm_num), f3 31 (by norm_num), f2 31 (by norm_num), f1 31 (by norm_num)]; exact h31')) (ESR.var (show s33.loc 40 = ((c.nrF j*c.ncF j : ℕ) : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 40 (by norm_num), f12 40 (by norm_num), f11 40 (by norm_num), f10 40 (by norm_num), f9 40 (by norm_num), f8 40 (by norm_num)]; exact v7)) (WH _ (by first | omega_lite | omega))) (ESR.const (W 6 (by first | omega_lite | omega)))
      (WH _ (by first | omega_lite | omega))) (ESR.load (ESR.addN (ESR.var (show s33.loc 26 = (c.G : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (ESR.const (W 1 (by first | omega_lite | omega))) (W _ (by first | omega_lite | omega))) (by first | omega_lite | omega)
        (show s33.mem (c.G+1) = ((l2weBits c.w (c.depF j) : ℕ) : ℤ) by rw [m33 (c.G+1) (by first | omega_lite | omega), m32 (c.G+1) (by first | omega_lite | omega), m31 (c.G+1) (by first | omega_lite | omega), m30 (c.G+1) (by first | omega_lite | omega), m29 (c.G+1) (by first | omega_lite | omega), m28 (c.G+1) (by first | omega_lite | omega), m27 (c.G+1) (by first | omega_lite | omega), m26 (c.G+1) (by first | omega_lite | omega), m25 (c.G+1) (by first | omega_lite | omega), m24 (c.G+1) (by first | omega_lite | omega), m23 (c.G+1) (by first | omega_lite | omega), m22 (c.G+1) (by first | omega_lite | omega), m21 (c.G+1) (by first | omega_lite | omega), m20 (c.G+1) (by first | omega_lite | omega), m19 (c.G+1) (by first | omega_lite | omega), m18 (c.G+1) (by first | omega_lite | omega), m17 (c.G+1) (by first | omega_lite | omega), m16 (c.G+1) (by first | omega_lite | omega), m15 (c.G+1) (by first | omega_lite | omega), m14 (c.G+1) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G1')
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lG 1 (by norm_num))))))))))))))))))))))) (WH _ (by first | omega_lite | omega)))
      (ESR.load (ESR.var (show s33.loc 26 = (c.G : ℤ) by rw [f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 26 (by norm_num), f12 26 (by norm_num), f11 26 (by norm_num), f10 26 (by norm_num), f9 26 (by norm_num), f8 26 (by norm_num), f7 26 (by norm_num), f6 26 (by norm_num), f5 26 (by norm_num), f4 26 (by norm_num), f3 26 (by norm_num), f2 26 (by norm_num), f1 26 (by norm_num)]; exact R26)) (by first | omega_lite | omega)
        (show s33.mem c.G = ((l2weSpan (c.depF j) : ℕ) : ℤ) by rw [m33 (c.G) (by first | omega_lite | omega), m32 (c.G) (by first | omega_lite | omega), m31 (c.G) (by first | omega_lite | omega), m30 (c.G) (by first | omega_lite | omega), m29 (c.G) (by first | omega_lite | omega), m28 (c.G) (by first | omega_lite | omega), m27 (c.G) (by first | omega_lite | omega), m26 (c.G) (by first | omega_lite | omega), m25 (c.G) (by first | omega_lite | omega), m24 (c.G) (by first | omega_lite | omega), m23 (c.G) (by first | omega_lite | omega), m22 (c.G) (by first | omega_lite | omega), m21 (c.G) (by first | omega_lite | omega), m20 (c.G) (by first | omega_lite | omega), m19 (c.G) (by first | omega_lite | omega), m18 (c.G) (by first | omega_lite | omega), m17 (c.G) (by first | omega_lite | omega), m16 (c.G) (by first | omega_lite | omega), m15 (c.G) (by first | omega_lite | omega), m14 (c.G) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8]; exact G0)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (show ((c.G : ℕ) : ℤ) ∈ rc by simpa using lG 0 (by norm_num))))))))))))))))))))))) (WH _ (by first | omega_lite | omega))) hblk)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) fun s34 vF fF mF => ?_  -- the post-state
  have hreg : ∀ y, y ≠ 33 → y ≠ 25 → y ≠ 35 → y ≠ 37 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 47 → y ≠ 48 → y ≠ 44 → y ≠ 31 → s34.loc y = s0.loc y := by
    intro y a33 a25 a35 a37 a38 a39 a40 a41 a42 a43 a47 a48 a44 a31
    rw [fF y a31, f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 y a44, f12 y a48, f11 y a47, f10 y a43, f9 y a42, f8 y a41, f7 y a40, f6 y a39, f5 y a38, f4 y a37, f3 y a35, f2 y a25, f1 y a33]
  have hreg' : ∀ y, (y < 25 ∨ (25 < y ∧ y < 31) ∨ y = 32 ∨ y = 46) → s34.loc y = s0.loc y :=
    fun y hy => hreg y (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
  refine ⟨by rw [hreg' 32 (by first | omega_lite | omega)]; exact h32,
    hR.of fun y hy _ _ _ _ _ _ _ _ _ _ h25 _ => hreg' y (by first | omega_lite | omega),
    by rw [htj]; exact vF, by rw [hreg' 46 (by first | omega_lite | omega)]; exact h46,
    by rw [htj, fF 47 (by norm_num), f33, f32, f31, f30, f29, f28, f27, f26, f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14, f13 47 (by norm_num), f12 47 (by norm_num), v11, hct]; push_cast; ring,
    fun z hz => (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hl0 hz)))))))))))))))))))))), fun z hz => ?_, fun j' hj' hj't => ?_⟩
  · rw [mF, m33 (z) (by first | omega_lite | omega), m32 (z) (by first | omega_lite | omega), m31 (z) (by first | omega_lite | omega), m30 (z) (by first | omega_lite | omega), m29 (z) (by first | omega_lite | omega), m28 (z) (by first | omega_lite | omega), m27 (z) (by first | omega_lite | omega), m26 (z) (by first | omega_lite | omega), m25 (z) (by first | omega_lite | omega), m24 (z) (by first | omega_lite | omega), m23 (z) (by first | omega_lite | omega), m22 (z) (by first | omega_lite | omega), m21 (z) (by first | omega_lite | omega), m20 (z) (by first | omega_lite | omega), m19 (z) (by first | omega_lite | omega), m18 (z) (by first | omega_lite | omega), m17 (z) (by first | omega_lite | omega), m16 (z) (by first | omega_lite | omega), m15 (z) (by first | omega_lite | omega), m14 (z) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (z) (by first | omega_lite | omega), m7, m6, m5, m4, m3, m2, m1]
    exact hm0 z hz
  rw [htj] at hj'
  rcases Nat.eq_or_lt_of_le hj' with hjj | hjj
  · subst hjj
    refine ⟨?_, ?_⟩
    · rw [l2weh_specW_eq c j hj hstk]
      intro q hq
      simp only [List.length_cons, List.length_nil] at hq
      interval_cases q
      · rw [Nat.add_zero]; rw [mF, m33 (c.src2+l2wehS*j) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j) (by first | omega_lite | omega), m15 (c.src2+l2wehS*j) (by first | omega_lite | omega), v14]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j+1) (by first | omega_lite | omega), v15]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j+2) (by first | omega_lite | omega), v16]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j+3) (by first | omega_lite | omega), v17]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j+4) (by first | omega_lite | omega), v18]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j+5) (by first | omega_lite | omega), v19]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j+6) (by first | omega_lite | omega), v20]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j+7) (by first | omega_lite | omega), v21]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j+8) (by first | omega_lite | omega), v22]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j+9) (by first | omega_lite | omega), v23]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j+10) (by first | omega_lite | omega), v24]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j+11) (by first | omega_lite | omega), v25]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j+12) (by first | omega_lite | omega), v26]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j+13) (by first | omega_lite | omega), v27]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j+14) (by first | omega_lite | omega), v28]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j+15) (by first | omega_lite | omega), v29]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j+16) (by first | omega_lite | omega), v30]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+17) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j+17) (by first | omega_lite | omega), v31]; try rfl
      · rw [mF, m33 (c.src2+l2wehS*j+18) (by first | omega_lite | omega), v32]; try rfl
      · rw [mF, v33]; try rfl
    · intro q h0 h1
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : n < 20 := by rw [hS] at h1; omega
      interval_cases n <;> simp
  · obtain ⟨hs, hspn⟩ := hjobs j' (by first | omega_lite | omega) hj't
    have hjj' : l2wehS*j+l2wehS ≤ l2wehS*j' := by
      calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
        _ ≤ l2wehS*j' := Nat.mul_le_mul_left _ hjj
    have hj't' : l2wehS*j'+l2wehS ≤ l2wehS*c.t := by
      calc l2wehS*j'+l2wehS = l2wehS*(j'+1) := by ring
        _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ hj't
    have hlen := c.specW_length_le j'
    refine ⟨fun q hq => ?_, fun q h0 h1 => ?_⟩
    · rw [mF, m33 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m32 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m31 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m30 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m29 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m28 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m27 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m26 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m25 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m24 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m23 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m22 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m21 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m20 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m19 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m18 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m17 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m16 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m15 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m14 (c.src2+l2wehS*j'+q) (by first | omega_lite | omega), m13, m12, m11, m10, m9, m8, gso (c.src2+l2wehS*j'+q) (Or.inr (by first | omega_lite | omega)), m7, m6, m5, m4, m3, m2, m1]
      exact hs q hq
    · exact (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (lr _ (hspn q h0 h1))))))))))))))))))))))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitHeaderPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the post glue

`l2weh_post_of` proves `l2weh_post`: the output of the header body, the lists' facts and the tiles
of `frontierL2WE_tiles` at `spec = rH+19` give `L2WEmitted`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A dense panel stated on equal shapes. -/
theorem l2weh_bridge {n a b n' a' b' : ℕ} (hn : n = n') (ha : a = a') (hb : b = b')
    {F : (Fin n → Fin a) → (Fin n → Fin b) → ℤ} {G : ℕ → ℕ → ℤ} {M : ℕ → ℤ}
    (hF : ∀ u v, F u v = G (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val)
    (hM : ∀ (u : Fin n' → Fin a') (v : Fin n' → Fin b'),
      M (h2QDenseIndex u v) = G (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val) :
    ∀ u v, M (h2QDenseIndex u v) = F u v := by
  subst hn ha hb
  intro u v
  rw [hF]
  exact hM u v

/-- The dense index lies in the panel. -/
theorem l2weh_index_lt {n a b : ℕ} (u : Fin n → Fin a) (v : Fin n → Fin b) :
    h2QDenseIndex u v < (a*b)^n := by
  unfold h2QDenseIndex
  have h1 := (finFunctionFinEquiv u).isLt
  have h2 := (finFunctionFinEquiv v).isLt
  rw [mul_pow]
  have : (finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val <
      ((finFunctionFinEquiv u).val+1)*b^n := by nlinarith
  exact this.trans_le (Nat.mul_le_mul_right _ h1)

set_option maxHeartbeats 8000000 in
/-- (post) from the tiles. -/
theorem l2weh_post_done : type_of% @l2weh_post := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr
    hTiles hP hword c hr hfr hsrc hD hw hwd σ' live' hOut
  obtain ⟨⟨hLaid,hlay11,hSeg,hspan8,hr8,hr0,hKept,hAlloc,hBPtr,hApart,hAAt⟩,hLists⟩ := hP
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  subst hr hfr hsrc hD
  obtain ⟨hA1,hA2,hA3,hA4,hA5⟩ := hAlloc
  have hlow : ∀ z < c.fr, σ'.mem z = mem z := olow
  have hfrH : c.fr+c.copies+5 ≤ c.src2 := by unfold L2welCfg.src2 L2welCfg.G; omega
  have hrH : c.rH = c.src2+l2wehS*c.t+109 := rfl
  have hS : l2wehS = 20 := rfl
  have ht : c.t = c.D.length := rfl
  have hIn := hLaid.1.1
  have hP1 : 1 < x.p := hIn.guard.1.2
  have hFit : (x.s*x.p)^4 ≤ x.n := hIn.guard.2.2
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan c.D := by
    rcases hAAt with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hword' : 4*((2^l2weWid (foldedScratchOracleTask.pars x) : ℕ) : ℤ)^2+
      4*(2^l2weWid (foldedScratchOracleTask.pars x) : ℕ)+16 ≤ lim.word := by
    have := hword; push_cast at this ⊢; exact this
  obtain ⟨T,hTw,hTt,hTbase,hTlo,hThi,hTst,hTwd,hTspec,hTorg,hTact,hTout,hTlay,hTpure,hTleft,
    hTjobs⟩ := hTiles hP1 hFit hPG hPO lim hword' (c.rH+19) (by omega)
  have hTt' : T.total = c.t := hTt
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) olive,by omega,T,
    ⟨c.src,c.src2,aPtr,bPtr,reqPtr,offPtr,?seg,ospan,le_refl _,hTspec,?org,hTpure,?specs,?spcLe,
      ?spcSpan,hTleft,?srcRows,by omega,?srcSpan,?jobs⟩,?out,hTlay⟩
  case seg =>
    have e : ([((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(T.w : ℤ),(T.total : ℤ),(T.base : ℤ),(T.hi : ℤ),
        (T.stage : ℤ),(T.width : ℤ),(c.src2 : ℤ),(T.org : ℤ)] : List ℤ) =
        [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),(c.stage : ℤ),
        (c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] := by
      have eo : T.org = c.src2+2*l2wehS*c.t := by rw [hTorg,hrH,← ht,hS]; omega
      rw [hTw,hTt,hTbase,hThi,hTst,hTwd,eo,← hw,← hwd]
      rfl
    rw [e]; exact oseg
  case org => rw [hTorg,hTlo,hTspec]; omega
  case specs =>
    intro j hj
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin c.D.length, jf.val = j := ⟨⟨j,by omega⟩,rfl⟩
    have hj' := jf.isLt
    rw [(hTjobs jf).1,← hw,← hwd]
    have h := (ojobs jf hj').1
    unfold L2welCfg.specW at h
    rw [List.getElem?_eq_getElem hj'] at h
    exact h
  case spcLe => rw [hTt',hrH,hS]; omega
  case spcSpan =>
    intro q h0 h1
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < 20*c.t := by rw [hTt'] at h1; exact_mod_cast h1
    have hj : n/20 < c.t := by omega
    have := (ojobs (n/20) hj).2 ((n%20 : ℕ) : ℤ) (Int.natCast_nonneg _) (by rw [hS]; exact_mod_cast Nat.mod_lt n (by norm_num))
    have e : ((c.src2 : ℕ) : ℤ)+((n : ℕ) : ℤ) = ((c.src2+l2wehS*(n/20) : ℕ) : ℤ)+((n%20 : ℕ) : ℤ) := by
      rw [hS]; omega
    rw [e]; exact this
  case srcRows =>
    intro j hj q hq
    have hj' : j < c.D.length := by omega
    have h := hA1 j hj' q hq
    simp only [List.length_cons,List.length_nil] at hq
    rw [hlow _ (by omega)]
    exact h
  case srcSpan =>
    rw [hTt']; exact fun q h0 h1 => olive (hA4 q h0 h1)
  case out =>
    rcases hTout with ⟨h0,hD0⟩|⟨inst,hW,hG,hR⟩
    · exact Or.inl ⟨h0,by simp [hTt,hD0]⟩
    · exact Or.inr ⟨inst,hW,c.D,hG,hR⟩
  case jobs =>
    intro j hj
    dsimp only
    obtain ⟨jf,rfl⟩ : ∃ jf : Fin c.D.length, jf.val = j := ⟨⟨j,by omega⟩,rfl⟩
    rcases hTout with ⟨-,hD0⟩|⟨inst,hW,hG,hR⟩
    · have h1 : c.D.length = 0 := by rw [hD0]; rfl
      have := jf.isLt; omega
    obtain ⟨-,hRj⟩ := hR
    obtain ⟨-,eR,eI,eC,-,eD,eN,-,eA,eB⟩ := hRj jf
    obtain ⟨-,hAa,-,hAr,-,hAo,hAsA,hAsR,hAsO⟩ := hA5 jf
    have hA : ∀ a < l2wAction.rows^c.D[jf].depth, ∀ cc < l2wAction.inner^c.D[jf].depth,
        mem (aPtr jf+(a*l2wAction.inner^c.D[jf].depth+cc)) =
          l2wAEntry x hp hn source plan hW c.D[jf] a cc := by
      rcases hAAt with ⟨-,hD0⟩|⟨inst',hW',hG',hA⟩
      · have h1 : c.D.length = 0 := by rw [hD0]; rfl
        have := jf.isLt; omega
      · exact hA jf
    obtain ⟨b,hb,hbB,hbS,hbV⟩ : ∃ b : ℕ, mem (bt+jf) = b ∧
        b+(l2wAction.inner*l2wAction.cols)^c.D[jf].depth ≤ r₀ ∧
        oracleLightDenseSpan live b ((l2wAction.inner*l2wAction.cols)^c.D[jf].depth) ∧
        ∀ (cc : Fin c.D[jf].depth → Fin l2wAction.inner) (v : Fin c.D[jf].depth → Fin l2wAction.cols),
          mem (b+h2QDenseIndex cc v) =
            l2wBEntry x hp hn source plan hW c.D[jf] (finFunctionFinEquiv cc).val (finFunctionFinEquiv v).val := by
      obtain ⟨-,-,-,hPan,-⟩ := hKept
      rcases hPan with ⟨-,hD0⟩|⟨inst',hW',hG',hbt,hbtS,hPj⟩
      · have h1 : c.D.length = 0 := by rw [hD0]; rfl
        have := jf.isLt; omega
      · exact hPj jf
    have hbP : b = bPtr jf := by
      have := hBPtr jf jf.isLt; rw [hb] at this; exact_mod_cast this
    subst hbP
    have hcnt : (T.jobs jf).b.count = l2weCnt c.D[jf] := eN
    refine ⟨?_,?_,fun i hi => ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine l2weh_bridge eD eR eI (M := fun z => σ'.mem (aPtr jf+z)) eA fun u cc => ?_
      have hlt := l2weh_index_lt u cc
      show σ'.mem (aPtr jf+h2QDenseIndex u cc) = _
      rw [hlow _ (by omega)]
      exact hA _ (finFunctionFinEquiv u).isLt _ (finFunctionFinEquiv cc).isLt
    · refine l2weh_bridge eD eI eC (M := fun z => σ'.mem (bPtr jf+z)) eB fun cc v => ?_
      have hlt := l2weh_index_lt cc v
      show σ'.mem (bPtr jf+h2QDenseIndex cc v) = _
      rw [hlow _ (by omega)]
      exact hbV cc v
    · rw [hcnt] at hi
      obtain ⟨q1,q2⟩ := hLists jf i hi
      obtain ⟨t1,t2⟩ := (hTjobs jf).2 i hi
      refine ⟨?_,?_⟩
      · rw [hlow _ (by omega),t1]; exact q1
      · rw [hlow _ (by omega),t2]; exact q2
    · rw [eR,eI,eD]; omega
    · rw [eI,eC,eD]; omega
    · rw [hcnt]; omega
    · rw [hcnt]; omega
    · rw [eR,eI,eD]; exact fun q h0 h1 => olive (hAsA q h0 h1)
    · rw [eI,eC,eD]; exact fun q h0 h1 => olive (hbS q h0 h1)
    · rw [hcnt]; exact fun q h0 h1 => olive (hAsR q h0 h1)
    · rw [hcnt]; exact fun q h0 h1 => olive (hAsO q h0 h1)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitHeaderDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: assembly

`frontierL2WE_header_of2` proves the header stage from the tiles, the decode and the lists' clock
and need. The native parts (round, walk, record, body) and the post glue are proved.
-/

namespace APSPResearch
namespace Frontier

/-- The header from the tiles, the decode, the clock and the need. -/
theorem frontierL2WE_header_of2 (hTiles : type_of% @frontierL2WE_tiles)
    (hDec : type_of% @l2weh_decode) (hClk : type_of% @l2wel_clockFits)
    (hNeed : type_of% @l2welNeed_poly) : type_of% @frontierL2WE_header :=
  frontierL2WE_header_of hTiles (l2wehBody_of (l2wehWalk_of l2wehRound_done)) hDec l2weh_post_done
    hClk hNeed

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsDecCore` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists decode: the shared core

`l2wel_decodeCore`: from the placed panels (`L2welPanelsAt`), `fr+64·2^w ≤ space` and the word,
the configuration `c` (with `c.width = l2Packed`), the data `E`, the prelude and walk facts, the
identities, the sizes, and the group starts (for the header stage).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The configuration of the stage. -/
def l2welCfgOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (r fr pr lay src tab stop hdr lengths : ℕ) :
    L2welCfg (mid x hp) (outer x hp) where
  r := r
  fr := fr
  pr := pr
  lay := lay
  src := src
  w := l2weWid (foldedScratchOracleTask.pars x)
  tab := tab
  stop := stop
  hdr := hdr
  lengths := lengths
  copies := l2Copies x hp plan
  n := x.n
  runs := runs x hp
  slab := slabWidth x hp
  S := l2weS1 x hp plan
  D := D

/-- The data of the stage. -/
def l2welDataOf (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (rp cp gp : ℕ → ℕ) : L2welData where
  rp := rp
  cp := cp
  gp := gp
  rowv := fun j a => ((D.map (·.rows)).getD j []).getD a 0
  c0 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).1
  c1 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).2.1
  c2 := fun j b => (((D.map (·.cols)).getD j []).getD b (0,0,0)).2.2
  run := fun j => (D.map (·.grp.run)).getD j 0
  side := fun j => (D.map fun J => if J.grp.side then 1 else 0).getD j 0
  pre := l2wePre x hp plan
  act := l2Active x hp plan

theorem l2wel_spanAt {live : Set ℤ} {a : ℕ} {L : ℤ} (h : oracleLightDenseSpan live a L) (i : ℕ)
    (hi : (i : ℤ) < L) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) hi; push_cast; exact this

theorem l2wel_getD_map' {α β : Type*} (D : List α) (f : α → β) (d : β) {j : ℕ} (hj : j < D.length) :
    (D.map f).getD j d = f D[j] := by
  simp [List.getD_eq_getElem?_getD,hj]

theorem l2wel_getD' {α : Type*} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) :
    l.getD j d = l[j] := by
  simp [List.getD_eq_getElem?_getD,hj]

theorem l2wel_size_arith {copies t sigma width P0 n2 W2 Wh : ℕ} (hA1 : 11*t+2*sigma+width ≤ P0)
    (hA2 : P0+200 ≤ Wh) (hpw : Wh*2 = W2) (hc : copies ≤ n2) (hbig : 40000*n2 ≤ W2) :
    copies+40*t+2*sigma+200 ≤ 64*W2 := by omega

theorem l2wel_sp_arith {P0 fr copies t n nn n2 K M S1 width W2 Wh space sigma : ℕ}
    (hA1 : 11*t+2*sigma+width ≤ P0) (hS : S1 ≤ width) (hA2 : P0+200 ≤ Wh) (hpw : Wh*2 = W2)
    (hc : copies ≤ n2) (hbig : 40000*n2 ≤ W2) (hnn : nn ≤ n2) (hn4 : 4*n ≤ n2) (hM : M ≤ 2*n)
    (hK : K ≤ 11*M) (hn : 0 < n) (hcell : fr+64*W2 ≤ space) :
    P0+(fr+copies+5+4*t)+nn+2*n+(2*K+1)+10107*M+1000*K+20000+S1 ≤ space := by omega

set_option maxHeartbeats 32000000 in
theorem l2wel_decodeCore {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hcell : fr+64*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space)
    (hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+
      4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      c.width = l2Packed x hp plan ∧ K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      (∀ q ≤ c.copies, E.pre q = ∑ i ∈ Finset.range q, E.act i) ∧
      ((r+2 : ℕ) : ℤ) ∈ live ∧ ((r+4 : ℕ) : ℤ) ∈ live ∧ ((r+5 : ℕ) : ℤ) ∈ live ∧
      c.copies+40*c.t+2*c.sigma+200 ≤ 64*2^l2weWid (foldedScratchOracleTask.pars x) ∧
      L2welIds x hp plan c E D ∧
      (∀ j < c.t, mem (E.gp j+8) = (((c.D.map fun J => J.grp.start).getD j 0 : ℕ) : ℤ) ∧
        ((E.gp j+8 : ℕ) : ℤ) ∈ live ∧ E.gp j+9 ≤ c.fr ∧
        (c.D.map fun J => J.grp.start).getD j 0 < outer x hp) := by
  obtain ⟨hLaid,hlr,hseg,hspan,hrf,hr0,hKept,hAlloc,-,-,hAAt⟩ := hP
  obtain ⟨hSI,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hrag,-,hL⟩ :=
    hLaid
  obtain ⟨hI,-,hGood,hfree⟩ := hSI
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,a9,a10,a11,a12,-,-⟩ := hL
  obtain ⟨hlpr,hpr0,hPlan,-,-⟩ := hKept
  obtain ⟨tab,hpseg,hpspan,hprtab,htabr,htabL,hjobs⟩ := hPlan
  choose rpF cpF gpF hJ using hjobs
  obtain ⟨-,hsrc0,hsrcr,hsrcL,-⟩ := hAlloc
  obtain ⟨-,hs1',hsn,hp1⟩ := hI.pre
  have hP1 : 1 < x.p := hI.guard.1.2
  have hFit4 : (x.s*x.p)^4 ≤ x.n := hI.guard.2.2
  have hPO : L2WPlanOut x hp hn source plan D := by
    rcases hAAt with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  obtain ⟨hHi,hDiv⟩ := l2et_hi_done hP1 hFit4 hGood hPO
  obtain ⟨h3M,hW11,hMW,h4Mx,h2W,-,-,-⟩ := pcLayout_size x hp hn hs1' hI.guard.2
  obtain ⟨hKiff,hK11,hMK⟩ := pcCeil_facts (mid x hp) (pcW x hp) (pcW_eq x hp)
  have hbig := l2wel_big x hn
  set W := l2weWid (foldedScratchOracleTask.pars x) with hWdef
  have hW400 : 400 ≤ W := l2weWid_ge _
  -- the data
  set rp : ℕ → ℕ := fun j => if h : j < D.length then rpF ⟨j,h⟩ else 0 with hrp
  set cp : ℕ → ℕ := fun j => if h : j < D.length then cpF ⟨j,h⟩ else 0 with hcp
  set gp : ℕ → ℕ := fun j => if h : j < D.length then gpF ⟨j,h⟩ else 0 with hgp
  set c := l2welCfgOf x hp plan D r fr pr gh.lay src tab gh.stop hdr lengths with hc
  set E := l2welDataOf x hp plan D rp cp gp with hE
  have ct : c.t = D.length := rfl
  have hwd : c.width = l2Packed x hp plan := by
    rw [l2we_packed_eq]; show 2*slabWidth x hp*l2weS1 x hp plan = _; ring
  have hP0e : c.P0 = l2weBank (l2Packed x hp plan) D+outer x hp*l2Packed x hp plan := by
    show 128+2*(D.map l2weCnt).sum+c.width+11*D.length+outer x hp*c.width = _
    rw [hwd]; unfold l2weBank l2weBase l2weStage; ring
  have hHiE : c.P0+(c.D.map (l2weBlk c.w)).sum = l2weHi W (l2Packed x hp plan) D := by
    rw [hP0e]; rfl

  -- the job rows
  have JF : ∀ j (hj : j < D.length),
      Seg mem (tab+8*j) [(rp j : ℤ),(D[j].rows.length : ℤ),(cp j : ℤ),(D[j].cols.length : ℤ),
        (D[j].depth : ℤ),(gp j : ℤ),0,0] ∧
      (∀ a (ha : a < D[j].rows.length), mem (rp j+a) = D[j].rows[a]) ∧
      (∀ b (hb : b < D[j].cols.length), Seg mem (cp j+3*b)
        [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)]) ∧
      Seg mem (gp j) (l2wGroupWords D[j].grp) ∧
      rp j+D[j].rows.length ≤ r₀ ∧ cp j+3*D[j].cols.length ≤ r₀ ∧ gp j+10 ≤ r₀ ∧
      oracleLightDenseSpan live (rp j) D[j].rows.length ∧
      oracleLightDenseSpan live (cp j) (3*D[j].cols.length) ∧ oracleLightDenseSpan live (gp j) 10 := by
    intro j hj
    have e1 : rp j = rpF ⟨j,hj⟩ := dif_pos hj
    have e2 : cp j = cpF ⟨j,hj⟩ := dif_pos hj
    have e3 : gp j = gpF ⟨j,hj⟩ := dif_pos hj
    obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10⟩ := hJ ⟨j,hj⟩
    simp only [Fin.getElem_fin] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    rw [e1,e2,e3]
    exact ⟨q1,fun a ha => q2 ⟨a,ha⟩,fun b hb => q3 ⟨b,hb⟩,q4,q5,q6,q7,q8,q9,q10⟩
  -- the good plan
  have GD : ∀ j (hj : j < D.length),
      (∀ a (ha : a < D[j].rows.length) b (hb : b < D[j].cols.length),
        ((D[j].cols[b].1*(x.n*x.n)+D[j].rows[a])*runs x hp+D[j].grp.run) < slabWidth x hp ∧
        D[j].cols[b].2.1 < l2Copies x hp plan ∧
        D[j].cols[b].2.2 < l2Active x hp plan D[j].cols[b].2.1) ∧
      0 < D[j].rows.length ∧ D[j].rows.length ≤ l2wAction.rows^D[j].depth ∧
      0 < D[j].cols.length ∧ D[j].cols.length ≤ l2wAction.cols^D[j].depth ∧
      D[j].grp.start < outer x hp := by
    rcases hAAt with ⟨-,hD0⟩|⟨inst,hW,hDg,-⟩
    · intro j hj; subst hD0; simp at hj
    · intro j hj
      obtain ⟨-,g2,-,-,g5⟩ := (hDg.2.2.1 ⟨j,hj⟩)
      obtain ⟨-,hst,-,-⟩ := l2et_count_done hDg
      have := hDg.2.2.1 ⟨j,hj⟩
      simp only [Fin.getElem_fin] at this
      obtain ⟨-,g2,g3,g4,g5⟩ := this
      have hs := hst ⟨j,hj⟩
      simp only [Fin.getElem_fin] at hs
      exact ⟨fun a ha b hb => l2wel_slot hDg j hj a ha b hb,g2,g3,g4,g5,hs⟩

  -- the context, the record, the header
  have ctxv : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have e0 : mem gh.stop = x.n := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 0 (by norm_num)
  have e5 : mem (gh.stop+5) = x.s := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 5 (by norm_num)
  have e6 : mem (gh.stop+6) = x.p := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 6 (by norm_num)
  have e9 : mem (gh.stop+9) = ((loBase x gh.fr₀ : ℕ) : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 9 (by norm_num)
  have e10 : mem (gh.stop+10) = ((loBase x gh.fr₀+slabWidth x hp : ℕ) : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using ctxv 10 (by norm_num)
  have lctx (i : ℕ) (hi : i < 14) : ((gh.stop+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hCtxL i (by omega)
  have llay (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hLayL i (by omega)
  have lrec (i : ℕ) (hi : i < 8) : ((r+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hspan i (by omega)
  have lpr (i : ℕ) (hi : i < 5) : ((pr+i : ℕ) : ℤ) ∈ live := l2wel_spanAt hpspan i (by omega)
  have lhdr (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := l2wel_spanAt a7 i (by omega)
  have hh1 : mem (hdr+1) = (l2Copies x hp plan : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hlen1 : 1 ≤ x.len := by
    have h1' : 1 ≤ (x.n+x.s-1)/x.s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2' : 1 ≤ x.n*x.n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    change 1 ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos h1' h2'
  have hslab1 : 1 ≤ slabWidth x hp := by
    change 1 ≤ x.len*runs x hp
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by simp [runs]))
  have hjobs : l2Copies x hp plan ≤ l2Jobs x hp plan := by
    change _ ≤ slabWidth x hp*l2Copies x hp plan
    exact Nat.le_mul_of_pos_left _ hslab1
  have llen (i : ℕ) (hi : i < l2Jobs x hp plan) : ((lengths+i : ℕ) : ℤ) ∈ live :=
    l2wel_spanAt a9 i (by exact_mod_cast hi)
  have ltab (i : ℕ) (hi : i < 8*D.length) : ((tab+i : ℕ) : ℤ) ∈ live :=
    l2wel_spanAt htabL i (by exact_mod_cast hi)

  -- sizes
  have hpaS : ∀ q < l2Copies x hp plan, l2wePre x hp plan q+l2Active x hp plan q ≤ l2weS1 x hp plan :=
    fun q hq => l2wel_pre_act x hp plan hq
  have hwdE : c.width = 2*slabWidth x hp*l2weS1 x hp plan := rfl
  have hSw : l2weS1 x hp plan ≤ c.width := by rw [hwdE]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcopies : l2Copies x hp plan ≤ (2*x.n)^2 := by
    have hcps := l2wc_copies_eq (x := x) (hp := hp) (plan := plan)
    have hE4 : l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp)) ≤ 4^mid x hp :=
      l2wj_channelCount_le (mid x hp)
    have hT : plan.shiftsL.length*plan.shiftsR.length ≤ 4^mid x hp :=
      calc _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul hGood.1 hGood.2.1
        _ = 4^mid x hp := by rw [← mul_pow]; norm_num
    rw [hcps]
    calc _ ≤ 4^mid x hp*4^mid x hp := Nat.mul_le_mul hE4 hT
      _ ≤ (2*x.n)*(2*x.n) := Nat.mul_le_mul h4Mx h4Mx
      _ = (2*x.n)^2 := by ring
  have hMn : mid x hp ≤ 2*x.n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4Mx
  have hpw : 2^(W-1)*2 = 2^W := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hHi' : c.P0+(c.D.map (l2weBlk c.w)).sum+200 ≤ 2^(W-1) := by
    rw [hHiE]; have := l2we_hi_ge W (l2Packed x hp plan) D; omega
  have hA1 : 11*c.t+2*c.sigma+c.width ≤ c.P0 := by
    have : 128+2*c.sigma+c.width+11*c.t+outer x hp*c.width = c.P0 := rfl
    omega
  have hA2 : c.P0+200 ≤ 2^(W-1) := by omega
  have hn2 : x.n*x.n ≤ (2*x.n)^2 := by rw [show (2*x.n)^2 = 4*(x.n*x.n) by ring]; omega
  have hn4 : 4*x.n ≤ (2*x.n)^2 := by rw [show (2*x.n)^2 = 4*(x.n*x.n) by ring]; have := Nat.le_mul_self x.n; omega
  have hcc : c.copies = l2Copies x hp plan := rfl
  have hsize : c.copies+40*c.t+2*c.sigma+200 ≤ 64*2^W :=
    l2wel_size_arith hA1 hA2 hpw (hcc ▸ hcopies) hbig
  have hspIn : c.P0+c.L+c.n*c.n+2*c.n+c.runs+10107*mid x hp+1000*pcW x hp+20000+
      (∑ i ∈ Finset.range c.copies, l2Active x hp plan i) ≤ lim.space := by
    have hLe : c.L = fr+l2Copies x hp plan+5+4*c.t := c.L_eq
    have hS1 : (∑ i ∈ Finset.range c.copies, l2Active x hp plan i) = l2weS1 x hp plan := rfl
    have hruns : c.runs = 2*pcW x hp+1 := rfl
    have hcn : c.n = x.n := rfl
    rw [hS1,hruns,hcn,hLe]
    exact l2wel_sp_arith hA1 hSw hA2 hpw hcopies hbig hn2 hn4 hMn hW11 hn hcell

  -- the data facts
  have enr : ∀ j (hj : j < D.length), c.nrF j = D[j].rows.length := fun j hj => l2wel_nr_eq D hj
  have enc : ∀ j (hj : j < D.length), c.ncF j = D[j].cols.length := fun j hj => l2wel_nc_eq D hj
  have edep : ∀ j (hj : j < D.length), c.depF j = D[j].depth := fun j hj => (c.dep_eq j hj).symm
  have erow : ∀ j (hj : j < D.length) a (ha : a < D[j].rows.length), E.rowv j a = D[j].rows[a] := by
    intro j hj a ha
    simp only [hE,l2welDataOf]
    rw [l2wel_getD_map' _ _ _ hj,l2wel_getD' _ _ ha]
  have ecol : ∀ j (hj : j < D.length) b (hb : b < D[j].cols.length),
      (E.c0 j b,E.c1 j b,E.c2 j b) = D[j].cols[b] := by
    intro j hj b hb
    simp only [hE,l2welDataOf]
    rw [l2wel_getD_map' _ _ _ hj,l2wel_getD' _ _ hb]
  have erun : ∀ j (hj : j < D.length), E.run j = D[j].grp.run := by
    intro j hj; simp only [hE,l2welDataOf]; rw [l2wel_getD_map' _ _ _ hj]
  have eside : ∀ j (hj : j < D.length), E.side j = if D[j].grp.side then 1 else 0 := by
    intro j hj; simp only [hE,l2welDataOf]; rw [l2wel_getD_map' _ _ _ hj]
  have estart : ∀ j (hj : j < D.length), (c.D.map fun J => J.grp.start).getD j 0 = D[j].grp.start :=
    fun j hj => l2wel_getD_map' _ _ _ hj
  have eE : E.rp = rp ∧ E.cp = cp ∧ E.gp = gp ∧ E.pre = l2wePre x hp plan ∧
      E.act = l2Active x hp plan := ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨eRp,eCp,eGp,ePre,eAct⟩ := eE
  -- the slot facts in the walk's terms
  have hslotW : ∀ j < c.t, ∀ a < c.nrF j, ∀ b < c.ncF j, (c.jcfg c.w E j).Q a b < c.slab ∧
      E.c1 j b < c.copies ∧ E.c2 j b < E.act (E.c1 j b) := by
    intro j hj a ha b hb
    rw [enr j hj] at ha; rw [enc j hj] at hb
    obtain ⟨q1,q2,q3⟩ := (GD j hj).1 a ha b hb
    have ec := ecol j hj b hb
    simp only [Prod.ext_iff] at ec
    obtain ⟨c0e,c1e,c2e⟩ := ec
    refine ⟨?_,?_,?_⟩
    · show (E.c0 j b*(x.n*x.n)+E.rowv j a)*runs x hp+E.run j < slabWidth x hp
      rw [c0e,erow j hj a ha,erun j hj]; exact q1
    · rw [c1e]; exact q2
    · rw [c1e,c2e,eAct]; exact q3
  have hsideW : ∀ j < c.t, E.side j ≤ 1 := by
    intro j hj; rw [eside j hj]; split_ifs <;> omega
  have hpaW : ∀ q < c.copies, E.pre q+E.act q ≤ c.S := fun q hq => by
    rw [ePre,eAct]; exact hpaS q hq
  have hRCW : ∀ j < c.t, c.nrF j ≤ l2wAction.rows^(c.depF j) ∧ c.ncF j ≤ l2wAction.cols^(c.depF j) := by
    intro j hj
    obtain ⟨-,-,g3,-,g5,-⟩ := GD j hj
    rw [enr j hj,enc j hj,edep j hj]; exact ⟨g3,g5⟩
  have hDivW : ∀ j < c.t, l2weDiv (c.depF j) < 2^(c.w-1) := by
    intro j hj; rw [edep j hj]; exact hDiv ⟨j,hj⟩
  have hfreeE : freeBase x hp gh.fr₀ = loBase x gh.fr₀+2*slabWidth x hp+Nat.size x.s+8 := rfl
  have hslabW : (c.slab : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show slabWidth x hp ≤ lim.space by omega)) hsw
  obtain ⟨wBits,wGeo,wTop,wOff,wQ,wReq⟩ := l2wel_words (lim := lim) c E (by show 2 ≤ W; omega) hHi' hDivW
    hword hslabW hRCW hslotW hsideW hpaW
  have hO : ((l2weO : ℕ) : ℤ) ≤ lim.word := by
    obtain ⟨-,-,-,-,-,-,-,hrc⟩ := l2wAction_spec
    have hact := l2eh_act.1
    have hA : l2weAct ≤ W := by
      have e1 : W = l2weW*(Nat.log 2 x.n+2) := rfl
      have e2 : l2weW = 200+64*l2weAct := rfl
      rw [e1,e2]; exact Nat.le_trans (by omega : l2weAct ≤ 200+64*l2weAct) (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 2^l2weAct ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hA
    have h3 : l2weO ≤ l2wAction.rank := hrc.2
    have h4 : 2^W ≤ (2^W)^2 := Nat.le_self_pow (by norm_num) _
    exact le_trans (by exact_mod_cast (show l2weO ≤ 4*(2^W)^2+4*2^W+16 by omega)) hword
  have hpcW : pcW x hp = mid x hp+outer x hp := rfl
  have hcL : c.L = fr+l2Copies x hp plan+5+4*D.length := c.L_eq
  refine ⟨c,E,x.s,x.p,loBase x gh.fr₀,pcW x hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hwd,by omega,?_,?_,
    fun q _ => rfl,lrec 2 (by norm_num),lrec 4 (by norm_num),lrec 5 (by norm_num),hsize,?_,?_⟩
  · -- the prelude facts
    refine ⟨by show frame [0,(r : ℤ),(fr : ℤ)] 1 = (r : ℤ); simp [frame],
      by show frame [0,(r : ℤ),(fr : ℤ)] 2 = (fr : ℤ); simp [frame],
      by show mem (r+1) = (pr : ℤ); simpa using hseg 1 (by simp),
      by show mem (r+3) = (gh.lay : ℤ); simpa using hseg 3 (by simp),
      by show mem (r+6) = (src : ℤ); simpa using hseg 6 (by simp),
      by show mem (r+7) = (W : ℤ); simpa using hseg 7 (by simp),
      by show mem (pr+1) = (tab : ℤ); simpa using hpseg 1 (by simp),
      by show mem (pr+2) = (D.length : ℤ); simpa using hpseg 2 (by simp),
      h1,h9,h10,hh1,e0,e5,e6,e9,e10,fun i hi => a10 i (by omega),?_,
      lrec 1 (by norm_num),lrec 3 (by norm_num),lrec 6 (by norm_num),lrec 7 (by norm_num),
      lpr 1 (by norm_num),lpr 2 (by norm_num),llay 1 (by norm_num),llay 9 (by norm_num),
      llay 10 (by norm_num),lhdr 1 (by norm_num),
      by show ((gh.stop : ℕ) : ℤ) ∈ live; simpa using lctx 0 (by norm_num),
      lctx 5 (by norm_num),lctx 6 (by norm_num),lctx 9 (by norm_num),lctx 10 (by norm_num),
      fun i hi => llen i (by omega),?_,hrf,by show pr+3 ≤ fr; omega,by show gh.lay+11 ≤ fr; omega,
      by show hdr+2 ≤ fr; omega,by show gh.stop+11 ≤ fr; omega,
      by show lengths+l2Copies x hp plan ≤ fr; omega,by show tab+8*D.length ≤ fr; omega,rfl,
      rfl,h4Mx,hKiff,hMK,by omega,rfl,hspIn,by show loBase x gh.fr₀+slabWidth x hp ≤ lim.space; omega,
      by show 2*slabWidth x hp ≤ lim.space; omega,
      fun z hz => le_trans (by exact_mod_cast hz) hsw⟩
    · intro j hj
      have sg := (JF j hj).1
      refine ⟨?_,?_⟩
      · show mem (tab+8*j+1) = ((l2welNr D j : ℕ) : ℤ)
        rw [l2wel_nr_eq D hj]; simpa using sg 1 (by simp)
      · show mem (tab+8*j+3) = ((l2welNc D j : ℕ) : ℤ)
        rw [l2wel_nc_eq D hj]; simpa using sg 3 (by simp)
    · intro j hj
      refine ⟨?_,?_⟩
      · have := ltab (8*j+1) (by omega); rwa [← Nat.add_assoc] at this
      · have := ltab (8*j+3) (by omega); rwa [← Nat.add_assoc] at this
  · -- the walk facts
    refine ⟨fun j hj => ?_,fun j hj q hq => ?_,by show tab+8*D.length ≤ fr; omega,fun j hj => ?_,
      fun j hj => ?_,by show src+4*D.length ≤ fr; omega,fun j hj a ha => ?_,fun j hj b hb => ?_,
      fun j hj b hb => ?_,fun q hq => ⟨a10 q (by omega),llen q (by omega)⟩,
      by show lengths+l2Copies x hp plan ≤ fr; omega,fun j hj => ?_,
      by show 1 ≤ 2*(mid x hp+outer x hp)+1; omega,hsw,hO,wBits,wGeo,wTop,wOff,wQ,wReq,by omega⟩
    · obtain ⟨sg,-⟩ := JF j hj
      refine ⟨by show mem (tab+8*j) = ((rp j : ℕ) : ℤ); simpa using sg 0 (by simp),?_,
        by show mem (tab+8*j+2) = ((cp j : ℕ) : ℤ); simpa using sg 2 (by simp),?_,?_,
        by show mem (tab+8*j+5) = ((gp j : ℕ) : ℤ); simpa using sg 5 (by simp)⟩
      · rw [enr j hj]; show mem (tab+8*j+1) = _; simpa using sg 1 (by simp)
      · rw [enc j hj]; show mem (tab+8*j+3) = _; simpa using sg 3 (by simp)
      · rw [edep j hj]; show mem (tab+8*j+4) = _; simpa using sg 4 (by simp)
    · have := ltab (8*j+q) (by omega); rwa [← Nat.add_assoc] at this
    · obtain ⟨-,-,-,sg4,-,-,g10,-,-,sp4⟩ := JF j hj
      refine ⟨?_,?_,l2wel_spanAt sp4 4 (by norm_num),l2wel_spanAt sp4 5 (by norm_num),by show gp j+6 ≤ fr; omega⟩
      · show mem (gp j+4) = _; rw [erun j hj]
        simpa [l2wGroupWords] using sg4 4 (by simp [l2wGroupWords])
      · show mem (gp j+5) = _; rw [eside j hj]
        cases hs : D[j].grp.side <;> simpa [l2wGroupWords,hs] using sg4 5 (by simp [l2wGroupWords])
    · refine ⟨l2wel_spanAt hsrcL (4*j) (by push_cast; omega),?_⟩
      have := l2wel_spanAt hsrcL (4*j+1) (by push_cast; omega); rwa [← Nat.add_assoc] at this
    · rw [enr j hj] at ha
      obtain ⟨-,sr,-,-,g5,-,-,sp1,-,-⟩ := JF j hj
      exact ⟨by rw [erow j hj a ha]; exact sr a ha,l2wel_spanAt sp1 a (by exact_mod_cast ha),
        by show rp j+a < fr; omega⟩
    · rw [enc j hj] at hb
      obtain ⟨-,-,sc,-,-,g6,-,-,sp2,-⟩ := JF j hj
      have ec := ecol j hj b hb
      simp only [Prod.ext_iff] at ec
      obtain ⟨c0e,c1e,c2e⟩ := ec
      have sg := sc b hb
      refine ⟨?_,?_,?_,l2wel_spanAt sp2 (3*b) (by push_cast; omega),?_,?_,
        by show cp j+3*b+2 < fr; omega⟩
      · show mem (cp j+3*b) = _; rw [c0e]; simpa using sg 0 (by simp)
      · show mem (cp j+3*b+1) = _; rw [c1e]; simpa using sg 1 (by simp)
      · show mem (cp j+3*b+2) = _; rw [c2e]; simpa using sg 2 (by simp)
      · have := l2wel_spanAt sp2 (3*b+1) (by push_cast; omega); rwa [← Nat.add_assoc] at this
      · have := l2wel_spanAt sp2 (3*b+2) (by push_cast; omega); rwa [← Nat.add_assoc] at this
    · rw [enc j hj] at hb
      obtain ⟨gs,g1,-,-,-,-⟩ := GD j hj
      have ec := ecol j hj b hb
      simp only [Prod.ext_iff] at ec
      rw [ec.2.1]; exact (gs 0 g1 b hb).2.1
    · obtain ⟨-,g1,-,g3,-,-⟩ := GD j hj
      rw [enr j hj,enc j hj]; exact ⟨g1,g3⟩
  · -- the identities
    exact l2wel_ids c E rfl rfl hP0e rfl rfl rfl rfl rfl (fun q => rfl) (fun q => rfl)
      (fun j hj a ha => erow j hj a ha) (fun j hj b hb => ecol j hj b hb) erun eside
      (fun j hj b hb => ((GD j hj).1 0 (GD j hj).2.1 b hb).2.1) (fun j hj => (GD j hj).2.2.1)
      (fun j hj => (GD j hj).2.2.2.2.1)
  · -- the group starts
    intro j hj
    obtain ⟨-,-,-,sg4,-,-,g10,-,-,sp4⟩ := JF j hj
    rw [estart j hj]
    exact ⟨by show mem (gp j+8) = _; simpa [l2wGroupWords] using sg4 8 (by simp [l2wGroupWords]),
      l2wel_spanAt sp4 8 (by norm_num),by show gp j+9 ≤ fr; omega,(GD j hj).2.2.2.2.2⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsDecDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists and header decodes

`l2wel_decode_done` and `l2weh_decode_done`, both from `l2wel_decodeCore`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2wel_decode_done : type_of% @l2wel_decode := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ d D aPtr bPtr reqPtr offPtr hP hOk
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,-,hK,I,F,hpre,l2,l4,l5,hsize,hid,-⟩ :=
    l2wel_decodeCore hP (by exact hOk.cells) (by exact hOk.word) hOk.space
  refine ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,hK,I,F,hpre,l2,l4,l5,?_,hid⟩
  have hL := c.L_eq
  show c.L+2*c.sigma+8 ≤ fr+64*2^l2weWid (foldedScratchOracleTask.pars x)
  omega

theorem l2weh_decode_done : type_of% @l2weh_decode := by
  intro ps lim x _ hp hn source plan gh mem live r fr pr bt lt src r₀ d D aPtr bPtr reqPtr offPtr hP hOk
  have hcell : fr+64*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space := by
    have : fr+2048*2^l2weWid (foldedScratchOracleTask.pars x) ≤ lim.space := hOk.cells
    omega
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,-,-,-,-,hsize,-,hst⟩ :=
    l2wel_decodeCore hP.1 hcell (by exact hOk.word) hOk.space
  refine ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,⟨fun j hj => hst j hj⟩,?_⟩
  have hL := c.L_eq
  show c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ fr+2048*2^l2weWid (foldedScratchOracleTask.pars x)
  have hs2 : c.src2 = c.fr+c.copies+5 := rfl
  have h20 : l2wehS = 20 := rfl
  rw [hs2,h20]
  omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_decode_done
#print axioms APSPResearch.Frontier.l2weh_decode_done

end

/-! ### merged from `FrontierL2_Build_EmitListsGlueClock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: the body time fits the H2 clock (`l2wel_clockFits`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- Off-regular bound of the copies. -/
def l2welCopB (pairC : ℕ) (pars : List ℕ) : ℕ :=
  lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)

theorem l2wel_copies_le (pairC : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (hGood : PlanGood x hp plan pairC) :
    l2Copies x hp plan ≤ l2welCopB pairC (foldedScratchOracleTask.pars x) := by
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*(Nat.log 2 x.n+1)^2 := hGood.2.2.1
  unfold l2Copies selectorLowChannelCardPrefix l2welCopB
  rw [lowRunSite_card]
  exact Nat.mul_le_mul_left _ hT

theorem l2wel_copB_le_width (pairC : ℕ) {pars : List ℕ} (h : 2 ≤ parN pars) (hs : 1 ≤ parS pars)
    (hsn : parS pars ≤ parN pars) :
    l2welCopB pairC pars ≤ l2WidthMax pairC pars := by
  unfold l2welCopB l2WidthMax h2WidthMax
  have h1 : 1 ≤ (parN pars+parS pars-1)/parS pars := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr; omega
  have h2 : 1 ≤ parN pars*parN pars := Nat.mul_pos (by omega) (by omega)
  have h3 : 1 ≤ selectorLowFullFoldCutoff (h2Mid pars) := by unfold selectorLowFullFoldCutoff; omega
  set C := lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)
  set Wd := (parN pars+parS pars-1)/parS pars*(parN pars*parN pars)*
    (2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1)
  have hW : 1 ≤ Wd := Nat.mul_pos (Nat.mul_pos h1 h2) (by omega)
  have : C ≤ Wd*C := Nat.le_mul_of_pos_left _ hW
  have : Wd*C ≤ 2*(Wd*C)*selectorLowFullFoldCutoff (h2Mid pars) := by nlinarith
  omega

theorem l2wel_clockFits_done : type_of% @l2wel_clockFits := by
  intro pairC hPanel
  obtain ⟨KE,NE,gE,hE⟩ := l2w_entriesFits_done pairC
  obtain ⟨KP,NP,gP,hP⟩ := hPanel
  obtain ⟨Cw,Nw,hWd⟩ := frontierL2Bd_widthEnv_done pairC
  refine ⟨53340*KE+60*l2welA*KP+122+60*Cw+1210, max (max NE NP) (max Nw 2),
    fun pars => 53340*h2Clock KE NE gE pars+60*l2welA*h2Clock KP NP gP pars+122*h2Mid pars+
      60*l2welCopB pairC pars+1210, ?_⟩
  intro x _ hp hn source plan D hGood hOut
  set pars := foldedScratchOracleTask.pars x with hpars
  have hMid : h2Mid pars = mid x hp := rfl
  have hCop := l2wel_copies_le pairC hGood
  -- the entries and the panel work
  obtain ⟨hEn, hPW, hDT⟩ : l2wEntries D ≤ h2Clock KE NE gE pars ∧
      (D.map l2wPanelWork).sum ≤ h2Clock KP NP gP pars ∧
      l2welDTime D+D.length ≤ l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D := by
    rcases hOut with ⟨_,rfl⟩ | ⟨hNZ,hW,hG⟩
    · simp [l2wEntries,l2welDTime]
    · refine ⟨?_,?_,?_⟩
      · exact (l2w_entries_le_done hG).trans (hE x hp plan hGood)
      · exact hP x hp hn source plan hW D hGood hG
      · refine l2wel_DTime_le D fun J hJ => ?_
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
        obtain ⟨_,a,_,b,_⟩ := hG.2.2.1 ⟨j,hj⟩
        exact ⟨a,b⟩
  have hLen : D.length ≤ l2welDTime D+D.length := Nat.le_add_left _ _
  -- the time of the body
  have hT : 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
      122*h2Mid pars+60*l2welCopB pairC pars+1210+60*(l2welA*(D.map l2wPanelWork).sum+889*l2wEntries D) := by
    have : l2Copies x hp plan ≤ l2welCopB pairC pars := hCop
    have e2 : (mid x hp) = h2Mid pars := hMid.symm
    omega
  have hT' : 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D ≤
      53340*h2Clock KE NE gE pars+60*l2welA*h2Clock KP NP gP pars+122*h2Mid pars+
        60*l2welCopB pairC pars+1210 := by
    have h1 : 60*l2welA*(D.map l2wPanelWork).sum ≤ 60*l2welA*h2Clock KP NP gP pars :=
      Nat.mul_le_mul_left _ hPW
    have h2 : 53340*l2wEntries D ≤ 53340*h2Clock KE NE gE pars := Nat.mul_le_mul_left _ hEn
    nlinarith
  refine hT'.trans ?_
  unfold h2Clock
  by_cases hR : h2Regular (max (max NE NP) (max Nw 2)) pars
  · rw [if_pos hR]
    have hRE : h2Regular NE pars := h2Regular_mono ((le_max_left _ _).trans (le_max_left _ _)) hR
    have hRP : h2Regular NP pars := h2Regular_mono ((le_max_right _ _).trans (le_max_left _ _)) hR
    have hRW : h2Regular (max Nw 2) pars := h2Regular_mono (le_max_right _ _) hR
    obtain ⟨hRW',h2n,hs1,hsn,-,hMidE⟩ := l2wel_regular_facts (N := Nw) hRW
    rw [if_pos hRE, if_pos hRP]
    have hw := hWd pars hRW'
    have hcb := (l2wel_copB_le_width pairC h2n hs1 hsn).trans hw
    set e := h2Env pars+1
    have e1 : 1 ≤ e := Nat.succ_pos _
    have hm' : h2Mid pars ≤ e := by omega
    have : 1210 ≤ 1210*e := Nat.le_mul_of_pos_right _ e1
    have k1 : 122*h2Mid pars ≤ 122*e := Nat.mul_le_mul_left _ hm'
    have k2 : 60*l2welCopB pairC pars ≤ 60*(Cw*e) := Nat.mul_le_mul_left _ hcb
    have hk : (53340*KE+60*l2welA*KP+122+60*Cw+1210)*e =
        53340*(KE*e)+60*l2welA*(KP*e)+122*e+60*(Cw*e)+1210*e := by ring
    rw [hk]
    linarith
  · rw [if_neg hR]
    simp only [Nat.add_zero]
    omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_clockFits_done

end

/-! ### merged from `FrontierL2_Build_EmitHeaderFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the stage

`frontierL2WE_header_final`: `frontierL2WE_header_of2` with the tiles, the decode, the clock and
the need.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_header_final : type_of% @frontierL2WE_header :=
  frontierL2WE_header_of2 frontierL2WE_tiles_done l2weh_decode_done l2wel_clockFits_done
    l2welNeed_poly_done

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WE_header_final

end

/-! ### merged from `FrontierL2_Build_EmitListsFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit lists: the stage

`frontierL2WE_lists_final`: `frontierL2WE_lists_of` with the body, the decode, the post, the clock
and the need.
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WE_lists_final : type_of% @frontierL2WE_lists :=
  frontierL2WE_lists_of l2welBody_iends_done l2wel_decode_done l2wel_post_done l2wel_clockFits_done
    l2welNeed_poly_done

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WE_lists_final

end

/-! ### merged from `FrontierL2_Build_WCostFuel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (3/3): `l2w_fuelSumFits`

Per group `g` (depth `d`, `ι = a.inner^d ≤ a.inner·I`, `ρ = a.rows^d = ι^{11/10}`,
`κ = a.cols^d`, `ρκ = ι^{121/10}`) every job costs `coef(d)·ρκ·ι^ε`. Charging as in the grid
bound: `ρκ ≤ ab+[b<κ]κa+[a<ρ]ρb+[both]ρκ`, so with wide groups (`κ ≤ C`)
`Σ_{j∈g} ρκ ≤ 2·E_g+2·ρ·C_g` and

  `Σ fuel ≤ Γ·(2·entries+2·a.inner²·Σ_g C_g·I_g^{11/10})`,
  `Γ = coef(1)·(W+2)·(a.inner·2^W)^ε ≤ c·L·n^{3·10⁻¹¹}`.

The entries line fits by `l2wc_entries_gen`, the inventory (`l2w_inventory` at `e = 11/10`) by
`l2wc_startup_regular`. Off the regular set: at most `entries` jobs, each
`≤ coef(1)·(W+2)·a.inner^{13(W+1)}`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-- The fuel coefficient is affine in the depth. -/
theorem l2wc_coef_le (d : ℕ) : l2wFuelCoef d ≤ l2wFuelCoef 1*(d+1) := by
  have key : ∀ b : ℕ, SelectorGeneratorConfig.machineCoefficient b d ≤ SelectorGeneratorConfig.machineCoefficient b 1*(d+1) := by  -- (pkg/port: generalize + nlinarith time out in the merged context)
    intro b
    unfold SelectorGeneratorConfig.machineCoefficient
    have h0 := Nat.zero_le (b*d)
    ring_nf
    linarith
  have k1 := key (l2wAction.rows*l2wAction.inner)
  have k2 := key (l2wAction.inner*l2wAction.cols)
  have k3 := key l2wAction.rank
  unfold l2wFuelCoef selectorBilinearMachineCoefficient
  linarith

theorem l2wc_two_rpow (m : ℕ) (r : ℝ) : ((2 : ℝ)^m)^r = (2 : ℝ)^((m : ℝ)*r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- `ι^{121/10+ε} = ρκ·ι^ε`. -/
theorem l2wc_rpow_eq (d : ℕ) :
    (((l2wAction.inner : ℕ) : ℝ)^d)^((121/10 : ℝ)+l2wEps) =
      ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*(((l2wAction.inner : ℕ) : ℝ)^d)^l2wEps := by
  obtain ⟨t,-,hr,hi,hc⟩ := l2wp_shape
  rw [Real.rpow_add (by rw [hi]; positivity)]
  congr 1
  rw [hr,hi,hc]
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, l2wc_two_rpow, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- `ρ = ι^{11/10}`. -/
theorem l2wc_rows_eq (d : ℕ) :
    ((l2wAction.rows^d : ℕ) : ℝ) = (((l2wAction.inner : ℕ) : ℝ)^d)^(11/10 : ℝ) := by
  obtain ⟨t,-,hr,hi,-⟩ := l2wp_shape
  rw [hr,hi]
  push_cast
  rw [← pow_mul, ← pow_mul, l2wc_two_rpow, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- Per-job arithmetic of the fuel charge. -/
theorem l2wc_job_arith {ρ κ a b : ℕ} (ha : a ≤ ρ) (hb : b ≤ κ) :
    ρ*κ ≤ a*b+(if b < κ then κ*a else 0)+(if a < ρ then ρ*b else 0)+
      (if a < ρ ∧ b < κ then ρ*κ else 0) := by
  by_cases ca : a < ρ <;> by_cases cb : b < κ <;> simp only [ca,cb,and_self,and_true,and_false,
    ite_true,ite_false]
  · omega
  · obtain rfl : b = κ := by omega
    omega
  · obtain rfl : a = ρ := by omega
    rw [mul_comm κ a]; omega
  · obtain rfl : a = ρ := by omega
    obtain rfl : b = κ := by omega
    omega

section Fuel

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- The fuel charge of one group: `Σ_{j∈g} ρκ ≤ 2·E_g+2·ρ·C_g`. -/
theorem l2wc_group_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (hWide : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        l2wAction.rows^(l2wDepth x hp hW g)*l2wAction.cols^(l2wDepth x hp hW g) ≤
      2*(∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        D[j].rows.length*D[j].cols.length)+
        2*(l2wAction.rows^(l2wDepth x hp hW g)*(l2wGroupCols D g).card) := by
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g) with hJ
  set d := l2wDepth x hp hW g
  set ρ := l2wAction.rows^d
  set κ := l2wAction.cols^d
  set R := (l2wGroupRows D g).card
  set C := (l2wGroupCols D g).card
  set E := ∑ j ∈ J, D[j].rows.length*D[j].cols.length
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  have hjob : ∀ j ∈ J, ρ*κ ≤ D[j].rows.length*D[j].cols.length+
      (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
      (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
      (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) := by
    intro j hj
    obtain ⟨-,-,ha,-,hb⟩ := h.2.2.1 j
    rw [hdep j hj] at ha hb
    exact l2wc_job_arith ha hb
  have hpart : ∀ i ∈ J, ∀ j ∈ J,
      (D[i].cols.length < κ → D[j].cols.length < κ → D[i].cols = D[j].cols) ∧
      (D[i].rows.length < ρ → D[j].rows.length < ρ → D[i].rows = D[j].rows) := by
    intro i hi j hj
    obtain ⟨-,-,hr,hc⟩ := h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)
    rw [hdep i hi,hdep j hj] at hr hc
    exact ⟨hc,hr⟩
  have hS1 : ∑ j ∈ J, (if D[j].cols.length < κ then κ*D[j].rows.length else 0) ≤ κ*R := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_rows_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hc := (hpart i hi j hj).1 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).1 with hr|hr
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hr
  have hS2 : ∑ j ∈ J, (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0) ≤ ρ*C := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_cols_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hr := (hpart i hi j hj).2 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).2.1 with hc|hc
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hc
  have hS3 : ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) ≤
      ρ*κ := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have : (J.filter fun j => D[j].rows.length < ρ ∧ D[j].cols.length < κ).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,hi1,hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj1,hj2⟩ := Finset.mem_filter.mp hj
      exact l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) ((hpart i hi j hj).2 hi1 hj1)
        ((hpart i hi j hj).1 hi2 hj2)
    calc _ ≤ 1*(ρ*κ) := Nat.mul_le_mul_right _ this
      _ = _ := one_mul _
  have hRC : R*C ≤ E := by
    have hE : E = (J.sigma fun j => (Finset.univ :
        Finset (Fin D[j].rows.length × Fin D[j].cols.length))).card := by
      rw [Finset.card_sigma]
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,E]
    rw [hE,← Finset.card_product]
    apply Finset.card_le_card_of_surjOn
      (fun e : L2WSlot x hp D => (D[e.1].rows[e.2.1],D[e.1].cols[e.2.2]))
    rintro ⟨r,c⟩ hrc
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hrc
    obtain ⟨e,hg,he1,he2⟩ := l2wp_product h hr hc
    refine ⟨e,?_,?_⟩
    · simp only [Finset.coe_sigma,Set.mem_sigma_iff,Finset.mem_coe,Finset.mem_univ,and_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    · simp only [he1,he2]
  have hκC : κ ≤ C := hWide
  have hsum : ∑ j ∈ J, ρ*κ ≤ E+κ*R+ρ*C+ρ*κ := by
    calc ∑ j ∈ J, ρ*κ ≤ ∑ j ∈ J, (D[j].rows.length*D[j].cols.length+
          (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
          (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
          (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0)) :=
          Finset.sum_le_sum hjob
      _ = E+∑ j ∈ J, (if D[j].cols.length < κ then κ*D[j].rows.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ then ρ*D[j].cols.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then ρ*κ else 0) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
      _ ≤ _ := by linarith [hS1,hS2,hS3]
  have h1 : κ*R ≤ R*C := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hκC
  have h3 : ρ*κ ≤ ρ*C := Nat.mul_le_mul_left _ hκC
  omega

/-- The fuel bound of a good plan with wide groups. -/
theorem l2wc_fuel_le (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    (D.map l2wFuelTerm).sum ≤ ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*
      (((l2wAction.inner : ℕ) : ℝ)*2^(l2Win x hp))^l2wEps*
      (2*(l2wEntries D : ℝ)+2*((l2wAction.inner : ℕ) : ℝ)^2*
        ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^(11/10 : ℝ)) := by
  set Γ := ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(((l2wAction.inner : ℕ) : ℝ)*2^(l2Win x hp))^l2wEps
    with hΓ
  set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
  have hA1 : (1 : ℝ) ≤ A := by
    have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
  have hε : (0 : ℝ) ≤ l2wEps := by unfold l2wEps; positivity
  have hΓ0 : 0 ≤ Γ := by positivity
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin D.length)), D[j].grp ∈ l2wGroupsOf D :=
    fun j _ => l2wp_mem_groups.mpr ⟨j,rfl⟩
  have hE : (l2wEntries D : ℝ) = ∑ g ∈ l2wGroupsOf D, ((∑ j ∈ Finset.univ.filter
      (fun j : Fin D.length => D[j].grp = g), D[j].rows.length*D[j].cols.length : ℕ) : ℝ) := by
    unfold l2wEntries
    rw [l2wp_sum_map,← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Nat.cast_sum _ _
  rw [← Fin.sum_univ_fun_getElem D l2wFuelTerm,← Finset.sum_fiberwise_of_maps_to hmaps,hE,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g hg
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g)
  set d := l2wDepth x hp hW g
  set I := l2wInner x hp hW g
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  -- per job
  have hι : ((l2wAction.inner^d : ℕ) : ℝ) ≤ A*(I : ℝ) := by
    have := l2wp_innerPow_le (hW := hW) g
    rw [hAdef]; exact_mod_cast this
  have hιW : A^d ≤ A*2^(l2Win x hp) := by
    have h1 : (I : ℝ) ≤ 2^(l2Win x hp) := by exact_mod_cast l2wp_inner_le (hW := hW) g
    have : A^d ≤ A*(I : ℝ) := by rw [hAdef]; push_cast at hι ⊢; exact hι
    exact this.trans (by gcongr)
  have hcoef : (l2wFuelCoef d : ℝ) ≤ ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ) := by
    have h1 := l2wc_coef_le d
    have h2 := l2wp_depth_le (hW := hW) g
    have : l2wFuelCoef d ≤ l2wFuelCoef 1*(l2Win x hp+2) :=
      h1.trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hjob : ∀ j ∈ J, l2wFuelTerm D[j] ≤ Γ*((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) := by
    intro j hj
    unfold l2wFuelTerm
    rw [hdep j hj, l2wc_rpow_eq]
    have hp0 : (0 : ℝ) ≤ A^d := by positivity
    have h2 : (A^d)^l2wEps ≤ (A*2^(l2Win x hp))^l2wEps := Real.rpow_le_rpow hp0 hιW hε
    rw [hΓ]
    calc (l2wFuelCoef d : ℝ)*(((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*(A^d)^l2wEps) ≤
        ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)*
          (A*2^(l2Win x hp))^l2wEps) := by gcongr
      _ = _ := by ring
  have hgrp := l2wc_group_le h g (hWide g hg)
  have hgrpR : (∑ j ∈ J, ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ)) ≤
      2*((∑ j ∈ J, D[j].rows.length*D[j].cols.length : ℕ) : ℝ)+
        2*(((l2wAction.rows^d : ℕ) : ℝ)*((l2wGroupCols D g).card : ℝ)) := by
    have : ((∑ j ∈ J, l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) ≤
        ((2*(∑ j ∈ J, D[j].rows.length*D[j].cols.length)+
          2*(l2wAction.rows^d*(l2wGroupCols D g).card) : ℕ) : ℝ) := by exact_mod_cast hgrp
    push_cast at this ⊢
    exact this
  have hρ : ((l2wAction.rows^d : ℕ) : ℝ) ≤ A^2*(I : ℝ)^(11/10 : ℝ) := by
    rw [l2wc_rows_eq]
    have h0 : (0 : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ)^d := by positivity
    have hι' : ((l2wAction.inner : ℕ) : ℝ)^d ≤ A*(I : ℝ) := by push_cast at hι; exact hι
    calc (((l2wAction.inner : ℕ) : ℝ)^d)^(11/10 : ℝ) ≤ (A*(I : ℝ))^(11/10 : ℝ) :=
          Real.rpow_le_rpow h0 hι' (by norm_num)
      _ = A^(11/10 : ℝ)*(I : ℝ)^(11/10 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ A^2*(I : ℝ)^(11/10 : ℝ) := by
          gcongr
          calc A^(11/10 : ℝ) ≤ A^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
            _ = A^2 := by norm_num
  calc ∑ j ∈ J, l2wFuelTerm D[j] ≤ ∑ j ∈ J, Γ*((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) :=
        Finset.sum_le_sum hjob
    _ = Γ*∑ j ∈ J, ((l2wAction.rows^d*l2wAction.cols^d : ℕ) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Γ*(2*((∑ j ∈ J, D[j].rows.length*D[j].cols.length : ℕ) : ℝ)+
        2*(A^2*(I : ℝ)^(11/10 : ℝ)*((l2wGroupCols D g).card : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hΓ0
        refine hgrpR.trans ?_
        gcongr
    _ = _ := by ring

/-- The crude bound: every job is at most `coef(1)·(W+2)·a.inner^{13(W+1)}`. -/
theorem l2wc_fuel_crude (h : L2WPlanGood x hp hn source plan hW D) :
    (D.map l2wFuelTerm).sum ≤ ((l2wEntries D*(l2wFuelCoef 1*(l2Win x hp+2))*
      l2wAction.inner^(13*(l2Win x hp+1)) : ℕ) : ℝ) := by
  set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
  have hA1 : (1 : ℝ) ≤ A := by
    have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
  rw [← Fin.sum_univ_fun_getElem D l2wFuelTerm,l2wEntries,l2wp_sum_map,Finset.sum_mul,
    Finset.sum_mul]
  push_cast
  apply Finset.sum_le_sum
  intro j _
  have hd := l2wp_depth_le (hW := hW) D[j].grp
  rw [← (h.2.2.1 j).1] at hd
  have hcoef : (l2wFuelCoef D[j].depth : ℝ) ≤ (l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2) := by
    have : l2wFuelCoef D[j].depth ≤ l2wFuelCoef 1*(l2Win x hp+2) :=
      (l2wc_coef_le _).trans (Nat.mul_le_mul_left _ (by omega))
    exact_mod_cast this
  have hpow : (A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤ A^(13*(l2Win x hp+1)) := by
    have h1 : (1 : ℝ) ≤ A^D[j].depth := one_le_pow₀ hA1
    calc (A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤ (A^D[j].depth)^(13 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by unfold l2wEps; norm_num)
      _ = A^(13*D[j].depth) := by
          rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm]
      _ ≤ A^(13*(l2Win x hp+1)) := pow_le_pow_right₀ hA1 (by omega)
  have hE1 : (1 : ℝ) ≤ ((D[j].rows.length*D[j].cols.length : ℕ) : ℝ) := by
    exact_mod_cast l2wp_job_entries h j
  unfold l2wFuelTerm
  calc (l2wFuelCoef D[j].depth : ℝ)*(A^D[j].depth)^((121/10 : ℝ)+l2wEps) ≤
      ((l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2))*A^(13*(l2Win x hp+1)) := by gcongr
    _ ≤ ((D[j].rows.length*D[j].cols.length : ℕ) : ℝ)*
        (((l2wFuelCoef 1 : ℝ)*((l2Win x hp : ℝ)+2))*A^(13*(l2Win x hp+1))) :=
        le_mul_of_one_le_left (by positivity) hE1
    _ = _ := by push_cast; ring

end Fuel

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_WCostFuelFits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, cost (3/3 b): `l2w_fuelSumFits`

On the regular set (`n ≥ N`): `W ≤ 2M`, `2^W ≤ 4^M ≤ 4sp ≤ 4n²`, so
`Γ = coef(1)·(W+2)·(a.inner·2^W)^ε ≤ 8·coef(1)·a.inner·L·n^{2ε}`, and the two lines of
`l2wc_fuel_le` fit by `l2wc_entries_gen` and `l2wc_startup_regular`. Off the regular set the
clock is the crude bound `l2wc_fuel_crude`, a function of `pars`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The off-regular clock of the fuel sum. -/
def l2wcFuelClock (pairC : ℕ) (pars : List ℕ) : ℕ :=
  l2wpEntriesClock pairC pars*(l2wFuelCoef 1*((36*h2Mid pars+24)/25+2))*
    l2wAction.inner^(13*((36*h2Mid pars+24)/25+1))

set_option maxHeartbeats 1000000 in
theorem l2w_fuelSumFits_done : type_of% @l2w_fuelSumFits := by
  intro pairC
  obtain ⟨Nw,hWide⟩ := l2w_cols_wide_done
  obtain ⟨CB,NB,hB⟩ := l2wc_entries_gen pairC (2*(8*l2wFuelCoef 1*l2wAction.inner)) (3/10^11)
    (by norm_num) (by norm_num)
    (fun pars => ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
      ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ))
    (fun pars _ => ⟨by positivity, le_rfl⟩)
  obtain ⟨KC,NC,hC⟩ := l2wc_startup_regular pairC
    (2*l2wAction.inner^2*(8*l2wFuelCoef 1*l2wAction.inner))
  refine ⟨CB+KC,max Nw (max NB NC),l2wcFuelClock pairC,?_⟩
  intro x _ hp hn source plan _ hW D hG h
  set pars := foldedScratchOracleTask.pars x with hpars
  have hPk : outer x hp*l2Packed x hp plan ≤ l2wpEntriesClock pairC pars :=
    Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG)
  have hEnt : l2wEntries D ≤ outer x hp*l2Packed x hp plan := l2wp_entries_le h
  unfold h2Clock
  split_ifs with hR
  · obtain ⟨hN,hs,hp2,hpb⟩ := id hR
    have hRw : h2Regular Nw pars := by
      unfold h2Regular; exact ⟨le_trans (le_max_left _ _) hN,hs,hp2,hpb⟩
    have hRB : h2Regular NB pars := by
      unfold h2Regular; exact ⟨le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN,hs,hp2,hpb⟩
    have hRC : h2Regular NC pars := by
      unfold h2Regular; exact ⟨le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN,hs,hp2,hpb⟩
    have hFuel := l2wc_fuel_le h (hWide x hp hn source plan hW D hRw h)
    have hInv := l2wp_inventory h (11/10 : ℝ) (by norm_num)
    have hBx := hB pars hRB
    beta_reduce at hBx
    have hCx := hC x hp plan hG hRC
    -- the regular geometry
    change x.s = fullFoldWitnessBlock x.n at hs
    change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
    change 2 ≤ x.p at hp2
    have hN2 : 2 ≤ x.n := by
      have : max Nw (max NB NC) ≤ x.n := hN
      by_contra hc
      -- regular forces `p ≤ n^{b+ε}` with `p ≥ 2`
      have hn1 : x.n ≤ 1 := by omega
      have h1 : (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ 1 := by
        rcases Nat.eq_zero_or_pos x.n with h0|h0
        · rw [h0]; push_cast
          rw [Real.zero_rpow (by unfold fullFoldWitnessBlockExponent; norm_num)]; norm_num
        · have : x.n = 1 := by omega
          rw [this]; simp
      have : (2 : ℝ) ≤ x.p := by exact_mod_cast hp2
      linarith
    have hn1 : 1 ≤ x.n := by omega
    have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) < x.n := by linarith
    obtain ⟨-,-,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
    rw [← hs] at hs1 hsn
    have hpn : x.p ≤ x.n := by
      have h1 : (x.p : ℝ) ≤ x.n := hpb.trans (by
        calc (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (x.n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = x.n := Real.rpow_one _)
      exact_mod_cast h1
    have hMc : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
    have hsp : 1 ≤ x.s*x.p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 : 4^(mid x hp) ≤ 4*(x.s*x.p) := hMc ▸ four_pow_clog_le _ hsp
    have hWM : l2Win x hp ≤ 2*mid x hp := by unfold l2Win; omega
    have h2W : (2 : ℝ)^(l2Win x hp) ≤ 4*(x.n : ℝ)^2 := by
      have h1 : 2^(l2Win x hp) ≤ 4*(x.n*x.n) := by
        calc 2^(l2Win x hp) ≤ 2^(2*mid x hp) := Nat.pow_le_pow_right (by norm_num) hWM
          _ = 4^(mid x hp) := by rw [pow_mul]; norm_num
          _ ≤ 4*(x.s*x.p) := hM4
          _ ≤ 4*(x.n*x.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
      have : ((2^(l2Win x hp) : ℕ) : ℝ) ≤ ((4*(x.n*x.n) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; nlinarith
    set A : ℝ := ((l2wAction.inner : ℕ) : ℝ) with hAdef
    have hA1 : (1 : ℝ) ≤ A := by
      have := l2wp_inner_two; rw [hAdef]; exact_mod_cast (show 1 ≤ l2wAction.inner by omega)
    set L : ℕ := Nat.log 2 x.n+mid x hp+1 with hL
    have hε : (0 : ℝ) ≤ l2wEps := by unfold l2wEps; positivity
    have hGpow : (A*2^(l2Win x hp))^l2wEps ≤ 4*A*(x.n : ℝ)^(3/10^11 : ℝ) := by
      have h1 : (A*2^(l2Win x hp))^l2wEps ≤ ((4*A)*(x.n : ℝ)^2)^l2wEps :=
        Real.rpow_le_rpow (by positivity) (by nlinarith) hε
      have h1' : ((4*A)*(x.n : ℝ)^2)^l2wEps = (4*A)^l2wEps*((x.n : ℝ)^2)^l2wEps :=
        Real.mul_rpow (by positivity) (by positivity)
      have h2 : (4*A)^l2wEps ≤ 4*A := by
        calc (4*A)^l2wEps ≤ (4*A)^(1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold l2wEps; norm_num)
          _ = 4*A := Real.rpow_one _
      have h3 : ((x.n : ℝ)^2)^l2wEps ≤ (x.n : ℝ)^(3/10^11 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        exact Real.rpow_le_rpow_of_exponent_le hnR (by unfold l2wEps; norm_num)
      calc _ ≤ _ := h1
        _ = _ := h1'
        _ ≤ (4*A)*(x.n : ℝ)^(3/10^11 : ℝ) := mul_le_mul h2 h3 (by positivity) (by positivity)
    have hcoefL : ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ) ≤ (l2wFuelCoef 1 : ℝ)*(2*(L : ℝ)) := by
      have : l2wFuelCoef 1*(l2Win x hp+2) ≤ l2wFuelCoef 1*(2*L) :=
        Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast this
    set Γ := ((l2wFuelCoef 1*(l2Win x hp+2) : ℕ) : ℝ)*(A*2^(l2Win x hp))^l2wEps with hΓ
    have hA0 : (0 : ℝ) ≤ A := by linarith
    have hAW0 : (0 : ℝ) ≤ A*2^(l2Win x hp) := mul_nonneg hA0 (pow_nonneg (by norm_num) _)
    have hΓ0 : 0 ≤ Γ := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hAW0 _)
    have hA2 : (0 : ℝ) ≤ 2*A^2 := mul_nonneg (by norm_num) (sq_nonneg A)
    have hΓ : Γ ≤ ((8*l2wFuelCoef 1*l2wAction.inner : ℕ) : ℝ)*(L : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ) := by
      calc Γ ≤ ((l2wFuelCoef 1 : ℝ)*(2*(L : ℝ)))*(4*A*(x.n : ℝ)^(3/10^11 : ℝ)) :=
            mul_le_mul hcoefL hGpow (Real.rpow_nonneg hAW0 _)
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
        _ = _ := by rw [hAdef]; push_cast; ring
    -- the entries line
    have hE1 : 2*Γ*(l2wEntries D : ℝ) ≤ ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
        ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ)*
        (((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) := by
      have hW1 : (l2wEntries D : ℝ) ≤
          (((⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*l2WidthMax pairC pars : ℕ) : ℝ) := by
        have : l2wEntries D ≤ (⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars)*
            l2WidthMax pairC pars :=
          hEnt.trans (Nat.mul_le_mul_left _ (frontierL2P_packed_done pairC x hp plan hG))
        exact_mod_cast this
      have h2 : 2*Γ ≤ ((2*(8*l2wFuelCoef 1*l2wAction.inner) : ℕ) : ℝ)*
          ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ)*(parN pars : ℝ)^(3/10^11 : ℝ) := by
        have e : ((Nat.log 2 (parN pars)+h2Mid pars+1 : ℕ) : ℝ) = (L : ℝ) := rfl
        have e2 : (parN pars : ℝ) = (x.n : ℝ) := rfl
        rw [e,e2]; push_cast at hΓ ⊢; linarith
      exact mul_le_mul h2 hW1 (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    -- the startup line
    have hE2 := hCx (2*A^2*Γ) (mul_nonneg hA2 hΓ0) (by
      have : 2*A^2*Γ ≤ 2*A^2*(((8*l2wFuelCoef 1*l2wAction.inner : ℕ) : ℝ)*(L : ℝ)*(x.n : ℝ)^(3/10^11 : ℝ)) :=
        mul_le_mul_of_nonneg_left hΓ hA2
      refine this.trans (le_of_eq ?_)
      rw [hAdef]; push_cast; ring)
    have hInvR : 2*A^2*Γ*∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*
        (l2wInner x hp hW g : ℝ)^(11/10 : ℝ) ≤ 2*A^2*Γ*l2wStartupCount x hp plan (11/10) :=
      mul_le_mul_of_nonneg_left hInv (mul_nonneg hA2 hΓ0)
    have hsum : (D.map l2wFuelTerm).sum ≤ ((CB : ℝ)+KC)*((h2Env pars : ℝ)+1) := by
      calc _ ≤ _ := hFuel
        _ = 2*Γ*(l2wEntries D : ℝ)+2*A^2*Γ*∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*
            (l2wInner x hp hW g : ℝ)^(11/10 : ℝ) := by ring
        _ ≤ _ := by linarith
    push_cast
    linarith
  · have h1 := l2wc_fuel_crude h
    have h2 : l2wEntries D*(l2wFuelCoef 1*(l2Win x hp+2))*l2wAction.inner^(13*(l2Win x hp+1)) ≤
        l2wcFuelClock pairC pars := by
      unfold l2wcFuelClock
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hEnt.trans hPk))
    have h3 : l2wcFuelClock pairC pars ≤ (CB+KC)*(h2Env pars+1)+l2wcFuelClock pairC pars :=
      Nat.le_add_left _ _
    have h4 := h2.trans h3
    refine h1.trans ?_
    exact_mod_cast h4

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2w_fuelSumFits_done

end

/-! ### merged from `FrontierL2_Build_BankFillFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier

/-- Closes the L2 bank fill stub: bank directory, vectors and sources are done; scatter is done. -/
theorem frontierL2WB_fill_final : type_of% @frontierL2WB_fill := fun ps =>
  frontierL2WB_fill_of ps (frontierL2WBF_bank_of ps (frontierL2WBK_dir_done ps) (frontierL2WBK_vec_done ps)
    frontierL2WBK_src_done) frontierL2WBF_scatter_done

end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.frontierL2WB_fill_final

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPar` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the parity loop `par(rp, L, sp, tg)` (shared by `fAddr`)

`par` returns `(Σ_{i<L} [mem[sp+i] = tg] · mem[rp+i]) mod 2` (`mem[rp+i] ∈ {0,1}`), read only. It
flips the register `5` on each hit. Registers `0 rp, 1 L, 2 sp, 3 tg, 4 i, 5 par, 6 bit, 7 dig,
8 hit`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fParBody : List Sm :=
  [.ld 6 (v 0 +' v 4), .ld 7 (v 2 +' v 4), .set 8 (k 0), .cset (.eq (v 7) (v 3)) 8 (v 6),
   .cset (.eq (v 8) (k 1)) 5 (k 1 -' v 5)]

def h2q3k1fPar : Stmt :=
  smStmt [.set 5 (k 0)] ;; (Stmt.for 4 (v 1) (smStmt h2q3k1fParBody) ;; smStmt [.set 0 (v 5)])

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1fPar_iter (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hb : ∀ i < L, (μ (rp+i)).toNat ≤ 1) :
    ∀ j ≤ L, (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 0 = rp ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 1 = L ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 2 = sp ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 3 = tg ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 4 = j ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 5 =
        h2q3k1fCntSum μ rp sp tg j % 2 ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCntSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have hbj := hb j (by omega)
    by_cases hc : (μ (sp+j)).toNat = tg
    · by_cases h1' : (μ (rp+j)).toNat = 1
      · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
          hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc, h1']
        simp only [h2q3k1fCntSum] at h5
        omega
      · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
          hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc, h1']
        have : (μ (rp+j)).toNat = 0 := by omega
        simp [this]
    · simp [smRun, h2q3k1fParBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]

theorem h2q3k1fPar_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [.set 5 (k 0)] h2q3k1fParBody [.set 0 (v 5)] 4 (v 1) n s0 = 34*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fParBody, Finset.sum_const, Cn.cost]
  omega

theorem h2q3k1fPar_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1fPar)
    (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hrp : rp+L ≤ B) (hsp : sp+L ≤ B) (hLB : L ≤ B) (h2 : 2 ≤ B)
    (hrs : rp+L ≤ lim.space) (hss : sp+L ≤ lim.space)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0)
    (hb : ∀ i < L, 0 ≤ μ (rp+i) ∧ (μ (rp+i)).toNat ≤ 1) (hd : ∀ i < L, 0 ≤ μ (sp+i)) :
    IMeets lim P p d [(rp : ℤ),(L : ℤ),(sp : ℤ),(tg : ℤ)] μ r0 (34*L+10)
      fun ret μ' r' => ret = ((h2q3k1fCntSum μ rp sp tg L % 2 : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fPar_iter E rp L sp tg μ r0 (fun i hi => (hb i hi).2)
  have hle := h2q3k1fCntSum_le μ rp sp tg
  refine (m3proc3_imeets (d := d) E hB [.set 5 (k 0)] [.set 0 (v 5)] h2q3k1fParBody 4 (v 1) L
    [rp, L, sp, tg] μ r0 hp ?_ ?_ ?_ ?_ ?_ ?_).mono (by rw [h2q3k1fPar_cost]) ?_
  · simp [smOk, Sm.ok, slRok, Expr.cost]
  · simp [h2q3k1fParBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2', h3, h4, h5, hm, hr'⟩ := hit j hj.le
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have e1 := hb j hj
    have e2 := hd j hj
    simp only [h2q3k1fParBody, smOk, Sm.ok, Sm.step, slRok, slEv, h0, h2', h4, h5, hm, hr', Cn.ok,
      Function.update_apply, Cn.b]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Int.toNat_natCast, h3]
    have e3 : sp+j ≤ B := by omega
    by_cases hc : (μ (sp+j)).toNat = tg
    all_goals (and_intros)
    all_goals try first | trivial | omega | exact hr j hj | exact hs j hj | exact e1.1 | exact e2
    all_goals (intro _)
    all_goals (try simp only [hc, decide_eq_true_eq, ↓reduceIte, Function.update_apply, Nat.reduceEqDiff, ite_true, ite_false] at *)
    all_goals (and_intros <;> first | trivial | omega)
  · simp [smOk, Sm.ok, slRok]
  · exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2', h3⟩
    obtain ⟨-, -, -, -, -, h5, hm, hr'⟩ := hit L le_rfl
    simp only [m3fin] at h1 h2' h3
    generalize smIter E h2q3k1fParBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) L = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2' h3
    exact ⟨by rw [h1, h5], by rw [h2', hm], hr' ▸ h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillAddr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the `GF(2)` address `addr(mat, dd, L, st, letter, pw)` (code, loop)

Registers `0 mat, 1 dd, 2 L, 3 st, 4 letter, 5 pw, 6 i, 7 acc, 8 rp, 9 par, 10 pwi, 11 t`. Row `i`
at `rp = mat+i*L`; `par` (library slot `b+1`) is the row parity of the hit positions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fAddrBody (b : ℕ) : List Sm :=
  [.set 8 (v 0 +' (v 6 *' v 2)), .call (b+1) [v 8, v 2, v 3, v 4] 9, .ld 10 (v 5 +' v 6),
   .set 11 (v 9 *' v 10), .set 7 (v 7 +' v 11)]

def h2q3k1fAddr (b : ℕ) : Stmt :=
  smStmt [.set 7 (k 0)] ;; (Stmt.for 6 (v 1) (smStmt (h2q3k1fAddrBody b)) ;; smStmt [.set 0 (v 7)])

def h2q3k1fAddrLib (b : ℕ) : Program := [h2q3k1fAddr b, h2q3k1fPar]

def h2q3k1fEP : SmEnv where
  O _ args μ := h2q3k1fCntSum μ (args.getD 0 0) (args.getD 2 0) (args.getD 3 0) (args.getD 1 0) % 2
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ args := 34*(args.getD 1 0)+10

/-- The accumulator after `j` rows. -/
def h2q3k1fAccSum (μ : ℕ → ℤ) (mat L st letter pw j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range j, (μ (pw+r)).toNat * (h2q3k1fCntSum μ (mat+r*L) st letter L % 2)

theorem h2q3k1fAccSum_lt (μ : ℕ → ℤ) (mat L st letter pw : ℕ) (dd : ℕ) (hp : ∀ r < dd, (μ (pw+r)).toNat = 2^r) (j : ℕ) (hj : j ≤ dd) :
    h2q3k1fAccSum μ mat L st letter pw j < 2^j := by
  induction j with
  | zero => simp [h2q3k1fAccSum]
  | succ j ih =>
    have ih := ih (by omega)
    unfold h2q3k1fAccSum at *
    rw [Finset.sum_range_succ, hp j (by omega), pow_succ]
    have : h2q3k1fCntSum μ (mat+j*L) st letter L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : 2^j * (h2q3k1fCntSum μ (mat+j*L) st letter L % 2) ≤ 2^j * 1 := Nat.mul_le_mul_left _ (by omega)
    omega

section

variable (b : ℕ)

theorem h2q3k1fAddr_iter (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ dd, (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 0 = mat ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 1 = dd ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 2 = L ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 3 = st ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 4 = letter ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 5 = pw ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 6 = j ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).ρ 7 =
        h2q3k1fAccSum μ mat L st letter pw j ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).μ = μ ∧
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fAccSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
    simp [smRun, h2q3k1fAddrBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7,
      hm, hr', h2q3k1fEP, List.map, h2q3k1fAccSum, Finset.sum_range_succ, mul_comm]

theorem h2q3k1fAddr_bodycost (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j ≤ dd) :
    smCost h2q3k1fEP (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) =
      34*L+35 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := h2q3k1fAddr_iter b mat dd L st letter pw μ r0 j hj
  generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fAddrBody, Sm.step, slEv, h2q3k1fEP, Function.update_apply, h2]
  omega

theorem h2q3k1fAddr_ok {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hq : P[b+1]? = some h2q3k1fPar) (hd : d < lim.depth) (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hsp : mat+dd*L ≤ lim.space) (hst : st+L ≤ lim.space) (hpws : pw+dd ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(dd+1) ≤ B) (h100 : 100 ≤ B) (hLB : L ≤ B)
    (hr : ∀ i < dd*L, ((mat+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hpr : ∀ i < dd, ((pw+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < dd, ∀ i < L, 0 ≤ μ (mat+r*L+i) ∧ (μ (mat+r*L+i)).toNat ≤ 1)
    (hdig : ∀ i < L, 0 ≤ μ (st+i)) (hpw : ∀ r < dd, μ (pw+r) = ((2^r : ℕ) : ℤ)) :
    ∀ j < dd, smOk h2q3k1fEP lim P d B (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr'⟩ := h2q3k1fAddr_iter b mat dd L st letter pw μ r0 j hj.le
  generalize smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j = s at *
  have hjL : j*L + L ≤ dd*L := by nlinarith
  have hlt := h2q3k1fAccSum_lt μ mat L st letter pw dd (fun r hr => by rw [hpw r hr, Int.toNat_natCast]) (j+1) (by omega)
  have hlt' : 2^(j+1) ≤ 2^(dd+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : μ (pw+j) = ((2^j : ℕ) : ℤ) := hpw j hj
  have hpj : 2^j ≤ 2^dd := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpj2 : 2^dd < 2^(dd+1) := by rw [pow_succ]; have := Nat.two_pow_pos dd; omega
  have hrow : ∀ i < L, ((mat+j*L+i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hr (j*L+i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hbj := hbit j hj
  have hacc : h2q3k1fAccSum μ mat L st letter pw (j+1) = h2q3k1fAccSum μ mat L st letter pw j +
      2^j * (h2q3k1fCntSum μ (mat+j*L) st letter L % 2) := by
    unfold h2q3k1fAccSum; rw [Finset.sum_range_succ, hpw j hj, Int.toNat_natCast, mul_comm]
  have hpwn : (μ (pw+j)).toNat = 2^j := by rw [hp2, Int.toNat_natCast]
  have hmod : h2q3k1fCntSum μ (mat+j*L) st letter L % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [smOk, h2q3k1fAddrBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
    h6, h7, hm, hr', h2q3k1fEP, List.map, Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
  and_intros
  all_goals try first | trivial | omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h4] <;> omega
  · intro r1 hr1
    refine (h2q3k1fPar_imeets h2q3k1fEP hB hq (mat+j*L) L st letter μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i hi))
      (fun i hi => hr1 (hs i hi)) hbj hdig).mono (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · exact hpr j hj
  · rw [hpwn]; nlinarith
  · rw [hpwn, mul_comm (h2q3k1fCntSum μ (mat+j*L) st letter L % 2)]; omega

theorem h2q3k1fAddr_cost (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost h2q3k1fEP [.set 7 (k 0)] (h2q3k1fAddrBody b) [.set 0 (v 7)] 6 (v 1) dd
      (m3init [mat, dd, L, st, letter, pw] μ r0) ≤ dd*(34*L+43)+10 := by
  unfold m3cost
  have : ∑ j ∈ Finset.range dd, (Expr.cost (v 1) + smCost h2q3k1fEP (h2q3k1fAddrBody b)
      (smIter h2q3k1fEP (h2q3k1fAddrBody b) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) j) + 7) =
      ∑ j ∈ Finset.range dd, (34*L+43) := Finset.sum_congr rfl fun j hj => by
    rw [h2q3k1fAddr_bodycost b mat dd L st letter pw μ r0 j (Finset.mem_range.1 hj).le]
    simp [Expr.cost]
    omega
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3k1fAddr_imeets {lim : Limits} {P : Program} {d B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3k1fAddr p)) (hq : P[p+1]? = some h2q3k1fPar) (hd : d < lim.depth)
    (mat dd L st letter pw : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : mat+dd*L ≤ lim.space) (hst : st+L ≤ lim.space) (hpws : pw+dd ≤ lim.space)
    (hsB : lim.space ≤ B) (hpowB : 2^(dd+1) ≤ B) (h100 : 100 ≤ B) (hLB : L ≤ B)
    (hr : ∀ i < dd*L, ((mat+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hpr : ∀ i < dd, ((pw+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < dd, ∀ i < L, 0 ≤ μ (mat+r*L+i) ∧ (μ (mat+r*L+i)).toNat ≤ 1)
    (hdig : ∀ i < L, 0 ≤ μ (st+i)) (hpw : ∀ r < dd, μ (pw+r) = ((2^r : ℕ) : ℤ)) :
    IMeets lim P p d [(mat : ℤ),(dd : ℤ),(L : ℤ),(st : ℤ),(letter : ℤ),(pw : ℤ)] μ r0
      (100*((dd+1)*(L+1)))
      fun ret μ' r' => ret = ((h2q3k1fAccSum μ mat L st letter pw dd : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fAddr_iter p mat dd L st letter pw μ r0
  have hok := h2q3k1fAddr_ok p hB hq hd mat dd L st letter pw μ r0 hsp hst hpws hsB hpowB h100 hLB hr hs hpr hbit hdig hpw
  have hddB : dd ≤ B := by
    have := Nat.lt_two_pow_self (n := dd+1); omega
  refine (m3proc3_imeets (d := d) h2q3k1fEP hB [.set 7 (k 0)] [.set 0 (v 7)] (h2q3k1fAddrBody p) 6 (v 1)
    dd [mat, dd, L, st, letter, pw] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, Sm.ok, slRok, Sm.step, slEv, m3init]
  · simp [h2q3k1fAddrBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · simp [smOk, Sm.ok, slRok]
  · exact le_trans (by exact_mod_cast hddB) hB
  · have := h2q3k1fAddr_cost p mat dd L st letter pw μ r0
    refine this.trans ?_
    nlinarith [Nat.zero_le (dd*L)]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, -, -, h5, hm, hr'⟩ := hit dd le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter h2q3k1fEP (h2q3k1fAddrBody p) 6 (smRun h2q3k1fEP [.set 7 (k 0)] (m3init [mat, dd, L, st, letter, pw] μ r0)) dd = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    exact ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillAddrDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the address helper `h2Q3K1a2_fAddr_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1fPar_ns (P : Program) (f : ℕ) : H2q3k1fNS P f h2q3k1fPar := by
  unfold h2q3k1fPar
  refine .seq (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial)
    (.seq ?_ (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns f _ fun a ha => ?_) .set))
  simp [h2q3k1fParBody] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> trivial

theorem h2q3k1fAddr_ns (P : Program) (b f : ℕ) (hq : P[b+1]? = some h2q3k1fPar) :
    H2q3k1fNS P (f+1) (h2q3k1fAddr b) := by
  unfold h2q3k1fAddr
  refine .seq (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial)
    (.seq ?_ (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns _ _ fun a ha => ?_) .set))
  simp [h2q3k1fAddrBody] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨f, rfl, fun body hb => by
    rw [hq] at hb; cases hb; exact h2q3k1fPar_ns P f⟩

/-- The row parity is the address bit. -/
theorem h2q3k1f_addr_bit {M k dd : ℕ} {l : ℕ} (μ : ℕ → ℤ) (mat st : ℕ)
    (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2)) (w : Fin (M+k) → Fin l) (letter : Fin l)
    (hM : ∀ (i : Fin dd) (j : Fin (M+k)), μ (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ))
    (hw : ∀ j : Fin (M+k), μ (st+j.val) = ((w j).val : ℤ)) (i : Fin dd) :
    h2q3k1fCntSum μ (mat+i.val*(M+k)) st letter.val (M+k) % 2 =
      if walshRawAddress Mx w letter i then 1 else 0 := by
  have e1 : h2q3k1fCntSum μ (mat+i.val*(M+k)) st letter.val (M+k) =
      ∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0 := by
    unfold h2q3k1fCntSum
    rw [← Fin.sum_univ_eq_sum_range (fun t => if (μ (st+t)).toNat = letter.val then
      (μ (mat+i.val*(M+k)+t)).toNat else 0) (M+k)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t, hM i t, Int.toNat_natCast, Int.toNat_natCast]
    by_cases h : w t = letter
    · simp [h]
    · have : (w t).val ≠ letter.val := fun hh => h (Fin.ext hh)
      simp [h, this]
  have e2 : (walshRawAddress Mx w letter i = true) ↔
      ((∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0) : ℕ) % 2 = 1 := by
    unfold walshRawAddress
    simp [walshVectorEquiv, walshBitEquiv, Matrix.mulVec, dotProduct]
    have hc : ((∑ t : Fin (M+k), if w t = letter then (Mx i t).val else 0 : ℕ) : ZMod 2) =
        ∑ x, if w x = letter then Mx i x else 0 := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [← hc, ← ZMod.val_natCast]
    exact (by decide : ∀ z : ZMod 2, z = 1 ↔ z.val = 1) _
  rw [e1]
  by_cases h : walshRawAddress Mx w letter i = true
  · simp [h]; exact e2.1 h
  · have := mt e2.2 h
    simp [h]; omega

theorem h2q3k1fAddr_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a2]? = some (h2q3k1fAddr A.a2))
    (hq : P[A.a2+1]? = some h2q3k1fPar) : H2Q3K1a2AddrSpec 100 A P := by
  intro lim d M k dd l mat st pw Mx w letter mem live hS hd hw hMat hdMat hW hdW hSeg hdPw hsp hss hps
  have hsw := hS.space_le
  have h100 := hS.const_le
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hw' : 2^(dd+1)*(M+k+1) ≤ B := by omega
  have hsB : lim.space ≤ B := by omega
  have hLB : M+k ≤ B := by nlinarith [Nat.two_pow_pos (dd+1)]
  have hpowB : 2^(dd+1) ≤ B := by nlinarith [Nat.zero_le (2^(dd+1)*(M+k))]
  have hB100 : 100 ≤ B := by omega
  have hpwv : ∀ r < dd, mem (pw+r) = ((2^r : ℕ) : ℤ) := fun r hr => by
    have := hSeg r (by simp [powList]; omega)
    simpa [powList] using this
  have hm := h2q3k1fAddr_imeets (lim := lim) (P := P) (d := d) (B := B) (p := A.a2) hBw.le hp hq
    (by omega) mat dd (M+k) st letter.val pw mem live hsp hss (by omega) hsB hpowB hB100 hLB
    (fun i hi => by
      have := hdMat i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hdW i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hdPw i (by positivity) (by exact_mod_cast (by omega : i < dd+1))
      simpa using this)
    (fun r hr i hi => by
      have := hMat ⟨r, hr⟩ ⟨i, hi⟩
      simp only at this; rw [this, Int.toNat_natCast]
      have := ZMod.val_lt (Mx ⟨r, hr⟩ ⟨i, hi⟩)
      exact ⟨by positivity, by omega⟩)
    (fun i hi => by
      have := hW ⟨i, hi⟩
      simp only at this; rw [this]; positivity)
    hpwv
  have hx := IMeets.exact hm (fun body hb => by
    rw [hp] at hb; cases hb
    have : lim.depth - d = (lim.depth - d - 1)+1 := by omega
    rw [this]; exact h2q3k1fAddr_ns P A.a2 _ hq)
  refine (hx.mono (by nlinarith [Nat.zero_le (dd*(M+k))]) ?_)
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨?_, h2, h4⟩
  rw [h1]
  congr 1
  unfold h2q3k1fAccSum h2q3k1aBits
  rw [← Fin.sum_univ_eq_sum_range (fun r => (mem (pw+r)).toNat *
    (h2q3k1fCntSum mem (mat+r*(M+k)) st letter.val (M+k) % 2)) dd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2q3k1f_addr_bit mem mat st Mx w letter hMat hW i, hpwv i i.isLt, Int.toNat_natCast]
  split_ifs <;> simp

/-- (F-2, proved) -/
theorem h2Q3K1a2_fAddr_done : type_of% @h2Q3K1a2_fAddr :=
  ⟨100, ⟨{ lib := fun A => h2q3k1fAddrLib A.a2
           len := 2
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a2 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp [h2q3k1fAddrLib])
             have e1 := hinst 1 (by simp [h2q3k1fAddrLib])
             simp only [h2q3k1fAddrLib, Nat.add_zero] at e0 e1
             subst h0
             exact h2q3k1fAddr_spec A P (by simpa using e0) (by simpa using e1) }⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPrepCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `prep` (code and postcondition)

`prep(r₀, side, pr)`, locals `0 r₀, 1 side, 2 pr, 3 rw, 4 r₁, 5 ctx, 6 fb, 7 mid, 8 dsc, 9 S, 10 L,
11 rc, 12 rp, 13 pw, 14 rg, 15 cn, 16 co, 17 k`. It follows `r₀+1 → rw`, `rw+1 → r₁`, `r₁+1 → ctx`,
`ctx+12 → fb` (the stored plan), halves the site count `S = mem[mem[rw+2]]` to get `L`, writes the
powers of two (`l2gPwBody`), the region rows (`l2f2RowsBody`) and the five header words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1afPrepBody (pH pW pR : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 1)) ;;
  .set 4 (M (v 3 +' k 1)) ;;
  .set 5 (M (v 4 +' k 1)) ;;
  .set 6 (M (v 5 +' k 12)) ;;
  .set 7 (M (v 0 +' k 7)) ;;
  .set 8 (M (v 3 +' k 2)) ;;
  .set 9 (M (v 8)) ;;
  .call pH [v 9] 10 ;;
  .set 11 (M (v 6 +' k 4)) ;;
  .set 12 (M (v 6 +' k 5)) ;;
  .set 13 (v 2 +' k 5) ;;
  .set 14 (v 13 +' v 10 +' k 1) ;;
  .set 15 (k 1 +' v 1) ;;
  .set 16 (k 2 -' v 1) ;;
  .set 17 (v 10 -' v 7) ;;
  .call pW [v 13, v 10] 30 ;;
  .call pR [v 12, v 11, v 14, v 10, v 13, v 15, v 16] 30 ;;
  .store (v 2) (v 7) ;;
  .store (v 2 +' k 1) (v 17) ;;
  .store (v 2 +' k 2) (v 11) ;;
  .store (v 2 +' k 3) (v 14) ;;
  .store (v 2 +' k 4) (v 13) ;;
  .set 0 (k 0)

/-- The library at `base`: `prep`, `half`, `pw`, `bits`, `rows`. -/
def h2q3k1afPrepLib (base : ℕ) : Program :=
  [h2q3k1afPrepBody (base+1) (base+2) (base+4), h2q3k1lHalf, l2gPwBody, l2gBitsBody,
    l2f2RowsBody (base+3)]

def h2q3k1afPrepTime (L rc : ℕ) : ℕ := rc*(32*L+100)+100*L+1000

/-- What `prep` leaves behind (`rg = pr+5+(L+1)`). -/
def H2q3k1afPrepPost (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (pr Mid L rc : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  (μ' pr = (Mid : ℤ) ∧ ((pr : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+1) = ((L-Mid : ℕ) : ℤ) ∧ ((pr+1 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+2) = (rc : ℤ) ∧ ((pr+2 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+3) = ((pr+5+(L+1) : ℕ) : ℤ) ∧ ((pr+3 : ℕ) : ℤ) ∈ r') ∧
  (μ' (pr+4) = ((pr+5 : ℕ) : ℤ) ∧ ((pr+4 : ℕ) : ℤ) ∈ r') ∧
  (∀ t ≤ L, μ' (pr+5+t) = ((2^t : ℕ) : ℤ) ∧ ((pr+5+t : ℕ) : ℤ) ∈ r') ∧
  (∀ q < rc, (∀ t < L, μ' (pr+5+(L+1)+q*(L+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((pr+5+(L+1)+q*(L+2)+t : ℕ) : ℤ) ∈ r') ∧
      (μ' (pr+5+(L+1)+q*(L+2)+L) = ((cN q : ℕ) : ℤ) ∧ ((pr+5+(L+1)+q*(L+2)+L : ℕ) : ℤ) ∈ r') ∧
      (μ' (pr+5+(L+1)+q*(L+2)+L+1) = ((cO q : ℕ) : ℤ) ∧
        ((pr+5+(L+1)+q*(L+2)+L+1 : ℕ) : ℤ) ∈ r'))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPrepRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `prep` as an `IMeets` (arithmetic level)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- A call-free environment (for the halving procedure). -/
def h2q3k1afE0 : SmEnv where
  O _ _ _ := 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ _ := 0

macro "h2q3k1aftm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,Light.M,h2q3k1afPrepTime]; omega))

set_option maxHeartbeats 16000000 in
theorem h2q3k1afPrep_imeets {lim : Limits} {P : Program} {d p pH pW pR pB : ℕ}
    (hP : P[p]? = some (h2q3k1afPrepBody pH pW pR)) (hH : P[pH]? = some h2q3k1lHalf)
    (hW : P[pW]? = some l2gPwBody) (hR : P[pR]? = some (l2f2RowsBody pB))
    (hB : P[pB]? = some l2gBitsBody) (hd : d+2 < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {r0 side pr rw r1 ctx fb Mid dsc L rc rp : ℕ} {mask cN cO : ℕ → ℕ}
    (hside : side ≤ 1)
    (e1 : μ (r0+1) = rw ∧ ((r0+1 : ℕ) : ℤ) ∈ r) (e2 : μ (rw+1) = r1 ∧ ((rw+1 : ℕ) : ℤ) ∈ r)
    (e3 : μ (r1+1) = ctx ∧ ((r1+1 : ℕ) : ℤ) ∈ r) (e4 : μ (ctx+12) = fb ∧ ((ctx+12 : ℕ) : ℤ) ∈ r)
    (e5 : μ (r0+7) = Mid ∧ ((r0+7 : ℕ) : ℤ) ∈ r) (e6 : μ (rw+2) = dsc ∧ ((rw+2 : ℕ) : ℤ) ∈ r)
    (e7 : μ dsc = ((2*L : ℕ) : ℤ) ∧ ((dsc : ℕ) : ℤ) ∈ r)
    (e8 : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (e9 : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hML : Mid ≤ L)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^L)
    (hcN : ∀ q < rc, μ (rp+3*q+(1+side)) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+(1+side) : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+(2-side)) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+(2-side) : ℕ) : ℤ) ∈ r)
    (l1 : r0+7 < pr) (l2 : rw+2 < pr) (l3 : r1+1 < pr) (l4 : ctx+12 < pr) (l5 : dsc < pr)
    (l6 : fb+5 < pr) (l7 : rp+3*rc+2 ≤ pr)
    (hspace : pr+5+(L+1)+rc*(L+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word) (h4L : ((4*L+4 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(r0 : ℤ),(side : ℤ),(pr : ℤ)] μ r (h2q3k1afPrepTime L rc)
      fun _ μ' r' => H2q3k1afPrepPost μ μ' r r' pr Mid L rc mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold h2q3k1afPrepBody
  have hW' : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 16 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h16
  have hd0 : d < lim.depth := by omega
  have hL1 : L + 1 ≤ 2^(L+1) := Nat.lt_two_pow_self.le
  set σ0 : State := ⟨frame [(r0 : ℤ),(side : ℤ),(pr : ℤ)],μ⟩ with hσ0
  refine IEnds.l2gSetS (z := (rw : ℤ)) (ESR.load (ESR.addN (za := r0) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega)))
    (by omega) e1.1 e1.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (r1 : ℤ)) (ESR.load (ESR.addN (za := rw) (zb := 1)
    (ESR.var (by simp [hσ0,frame])) (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega)))
    (by omega) e2.1 e2.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (ctx : ℤ)) (ESR.load (ESR.addN (za := r1) (zb := 1)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega)))
    (hW' _ (by omega))) (by omega) e3.1 e3.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (fb : ℤ)) (ESR.load (ESR.addN (za := ctx) (zb := 12)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 12) (hk 12 (by omega)))
    (hW' _ (by omega))) (by omega) e4.1 e4.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (Mid : ℤ)) (ESR.load (ESR.addN (za := r0) (zb := 7)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 7) (hk 7 (by omega)))
    (hW' _ (by omega))) (by omega) e5.1 e5.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (dsc : ℤ)) (ESR.load (ESR.addN (za := rw) (zb := 2)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega)))
    (hW' _ (by omega))) (by omega) e6.1 e6.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((2*L : ℕ) : ℤ)) (ESR.load (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (by omega) e7.1 e7.2) (by h2q3k1aftm) ?_
  refine IEnds.l2gCallS (x := 10) (T' := 60*L+40) (vals := [((2*L : ℕ) : ℤ)])
    (R := fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r ⊆ r') ?hp ?hargs hd0 ?hT ?cont
  case hp => exact h2q3k1l_half_imeets h2q3k1afE0 h4L hH L le_rfl μ r (by omega)
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil
  case hT => h2q3k1aftm
  case cont =>
  rintro ret μ1 r1' ⟨rfl, hμ, hs1⟩
  have hμ' : μ = μ1 := hμ.symm
  subst hμ'
  have hLE : Mid ≤ L := hML
  refine IEnds.l2gSetS (z := (rc : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 4)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega)))
    (hW' _ (by omega))) (by omega) e8.1 (hs1 e8.2)) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := (rp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 5)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega)))
    (hW' _ (by omega))) (by omega) e9.1 (hs1 e9.2)) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((pr+5 : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 5)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega)))
    (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((pr+5+(L+1) : ℕ) : ℤ)) (ESR.l2f2To (ESR.addN (za := pr+5+L) (zb := 1)
    (ESR.addN (za := pr+5) (zb := L) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW' _ (by omega)))
    (ESR.const (n := 1) (hk 1 (by omega))) (hW' _ (by omega))) (by push_cast; ring))
    (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((1+side : ℕ) : ℤ)) (ESR.addN (za := 1) (zb := side)
    (ESR.const (n := 1) (hk 1 (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((2-side : ℕ) : ℤ)) (ESR.subN (za := 2) (zb := side)
    (ESR.const (n := 2) (hk 2 (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (by omega) (hW' _ (by omega))) (by h2q3k1aftm) ?_
  refine IEnds.l2gSetS (z := ((L-Mid : ℕ) : ℤ)) (ESR.subN (za := L) (zb := Mid)
    (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) hML (hW' _ (by omega)))
    (by h2q3k1aftm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 23*L+9) (vals := [((pr+5 : ℕ) : ℤ),(L : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r1' r' (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hW (by omega) hw hsw
  case hargs =>
    refine .cons (ESR.var ?_) (.cons (ESR.var ?_) .nil)
    · simp [hσ0,frame,Function.update_apply]
    · simp [hσ0,frame,Function.update_apply]
  case hT => h2q3k1aftm
  case cont =>
  rintro ret2 μ2 r2 hR2
  have hb2 : ∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ2 z = μ z := fun z hz =>
    hR2.2.1 z (by omega)
  have hs2 : r ⊆ r2 := hs1.trans hR2.2.2.1
  have hpw2 : GRd μ2 r2 (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ)) := hR2.rd
  have hpL : 2^L ≤ 2^(L+1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
  have hwL : ((2^L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpL) hw
  have h3w : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  have hmask2' : ∀ q < rc, μ2 (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hmask q hq).1, hs2 (hmask q hq).2⟩
  have hcN2 : ∀ q < rc, μ2 (rp+3*q+(1+side)) = ((cN q : ℕ) : ℤ) ∧
      ((rp+3*q+(1+side) : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hcN q hq).1, hs2 (hcN q hq).2⟩
  have hcO2 : ∀ q < rc, μ2 (rp+3*q+(2-side)) = ((cO q : ℕ) : ℤ) ∧
      ((rp+3*q+(2-side) : ℕ) : ℤ) ∈ r2 := fun q hq =>
    ⟨by rw [hb2 _ (Or.inl (by omega))]; exact (hcO q hq).1, hs2 (hcO q hq).2⟩
  refine IEnds.l2gCallS (x := 30) (T' := rc*(32*L+100)+20)
    (vals := [(rp : ℤ),(rc : ℤ),((pr+5+(L+1) : ℕ) : ℤ),(L : ℤ),((pr+5 : ℕ) : ℤ),((1+side : ℕ) : ℤ),
      ((2-side : ℕ) : ℤ)])
    (R := fun _ μ' r' => L2f2RowsAt μ2 μ' r2 r' (pr+5+(L+1)) L rc mask cN cO) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Rows_imeets hR hB (by omega) hmask2' hmask2 hcN2 hcO2 (by omega) (by omega)
      (hpw2.mono subset_rfl (by omega)) (Or.inl (by omega)) (by omega) (by omega) (by omega) hsw hwL h3w
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))))
  case hT => h2q3k1aftm
  case cont =>
  rintro ret3 μ3 r3 hRW
  have hb3 : ∀ z, (z < pr ∨ pr+5+(L+1)+rc*(L+2) ≤ z) → μ3 z = μ z := fun z hz => by
    rw [hRW.1 z (by omega), hb2 z hz]
  have hs3 : r ⊆ r3 := hs2.trans hRW.2.1
  have hpw3 : GRd μ3 r3 (pr+5) (L+1) (fun t => ((2^t : ℕ) : ℤ)) := fun t ht =>
    ⟨by rw [hRW.1 _ (Or.inl (by omega))]; exact (hpw2 t ht).1, hRW.2.1 (hpw2 t ht).2⟩
  refine IEnds.l2f2StoreS (b := pr) (z := (Mid : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+1) (z := ((L-Mid : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 1)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+2) (z := (rc : ℤ)) (ESR.addN (za := pr) (zb := 2)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+3) (z := ((pr+5+(L+1) : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 3)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 3) (hk 3 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2f2StoreS (b := pr+4) (z := ((pr+5 : ℕ) : ℤ)) (ESR.addN (za := pr) (zb := 4)
    (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega)))
    (hW' _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega)
    (by h2q3k1aftm) ?_
  refine IEnds.l2gSetL (z := ((0 : ℕ) : ℤ)) (ESR.const (n := 0) (hk 0 (by omega)))
    (by h2q3k1aftm) ?_
  dsimp only
  have hU : ∀ z, pr+5 ≤ z → (Function.update (Function.update (Function.update (Function.update
      (Function.update μ3 pr (Mid : ℤ)) (pr+1) ((L-Mid : ℕ) : ℤ)) (pr+2) (rc : ℤ))
      (pr+3) ((pr+5+(L+1) : ℕ) : ℤ)) (pr+4) ((pr+5 : ℕ) : ℤ)) z = μ3 z := fun z hz => by
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨fun z hz => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun q hq => ?_⟩
  · rcases hz with hz | hz
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hb3 z (Or.inl hz)
    · rw [hU z (by omega)]; exact hb3 z (Or.inr hz)
  · simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hs3 hx)))))
  · simp
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp
  · rw [hU _ (by omega)]
    refine ⟨(hpw3 t (by omega)).1, ?_⟩
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hpw3 t (by omega)).2))))
  · obtain ⟨hb, hn, ho⟩ := hRW.2.2 q hq
    refine ⟨fun t ht => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [hU _ (by omega)]; exact (hb t ht).1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hb t ht).2))))
    · rw [hU _ (by omega)]; exact hn.1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn.2))))
    · rw [hU _ (by omega)]; exact ho.1
    · simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ho.2))))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPrepCtx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the output of `prep` is `H2Q3K1a2FCtxAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1af_ctxAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {pr rc : ℕ}
    (hreg : plan.regions = Finset.range rc)
    (hpost : H2q3k1afPrepPost μ μ' r r' pr (mid x hp) (mid x hp+outer x hp) rc
      (fun q => siteMask (plan.sites q)) (fun q => if right then plan.capR q else plan.capL q)
      (fun q => if right then plan.capL q else plan.capR q)) :
    H2Q3K1a2FCtxAt plan right μ' r' pr := by
  obtain ⟨-, -, h0, h1, h2, h3, h4, hpw, hrows⟩ := hpost
  have hk : mid x hp+outer x hp-mid x hp = outer x hp := by omega
  rw [hk] at h1
  refine ⟨rc, ?_, ?_, ?_, ?_, hreg, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simpa using h0.1
    · simpa using h1.1
    · simpa using h2.1
    · simpa using h3.1
    · simpa using h4.1
  · intro i hi0 hi1
    lift i to ℕ using hi0
    have hi5 : i < 5 := by exact_mod_cast hi1
    interval_cases i
    · simpa using h0.2
    · simpa using h1.2
    · simpa using h2.2
    · simpa using h3.2
    · simpa using h4.2
  · intro i hi
    simp only [length_powList] at hi
    rw [getElem_powList]
    have := (hpw i (by omega)).1
    rw [this]
  · intro i hi0 hi1
    lift i to ℕ using hi0
    have hi5 : i < mid x hp+outer x hp+1 := by exact_mod_cast hi1
    have := (hpw i (by omega)).2
    convert this using 1; push_cast; ring
  · refine ⟨fun q hq => ⟨fun t => ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨hb, -, -⟩ := hrows q hq
      have := (hb t.val t.isLt).1
      rw [this]
      simp only []
      rw [l2wf2_siteBit]
      by_cases h : t ∈ plan.sites q <;> simp [h]
    · obtain ⟨-, hn, -⟩ := hrows q hq
      exact hn.1.trans (by cases right <;> rfl)
    · obtain ⟨-, -, ho⟩ := hrows q hq
      exact ho.1.trans (by cases right <;> rfl)
    · intro i hi0 hi1
      lift i to ℕ using hi0
      have hi' : i < rc*(mid x hp+outer x hp+2) := by exact_mod_cast hi1
      have hq : i/(mid x hp+outer x hp+2) < rc := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith
      have hm : i%(mid x hp+outer x hp+2) < mid x hp+outer x hp+2 := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod' i (mid x hp+outer x hp+2)
      obtain ⟨hb, hn, ho⟩ := hrows _ hq
      have key : ∀ m : ℕ, m = pr+5+(mid x hp+outer x hp+1)+i → ((m : ℕ) : ℤ) ∈ r' →
          (↑pr + 5 + (↑(mid x hp) + ↑(outer x hp) + 1) + (i : ℤ) : ℤ) ∈ r' := by
        intro m hm h; subst hm; convert h using 1; push_cast; ring
      have hsplit : pr+5+(mid x hp+outer x hp+1)+i = pr+5+(mid x hp+outer x hp+1)+
          (i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+i%(mid x hp+outer x hp+2) := by
        have := Nat.div_add_mod' i (mid x hp+outer x hp+2); omega
      rcases Nat.lt_or_ge (i%(mid x hp+outer x hp+2)) (mid x hp+outer x hp) with h | h
      · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
          i%(mid x hp+outer x hp+2)) hsplit.symm ((hb _ h).2)
      · have : i%(mid x hp+outer x hp+2) = mid x hp+outer x hp ∨
            i%(mid x hp+outer x hp+2) = mid x hp+outer x hp+1 := by omega
        rcases this with h' | h'
        · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
            (mid x hp+outer x hp)) (by rw [hsplit, h']) hn.2
        · exact key (pr+5+(mid x hp+outer x hp+1)+(i/(mid x hp+outer x hp+2))*(mid x hp+outer x hp+2)+
            (mid x hp+outer x hp)+1) (by rw [hsplit, h']; ring) ho.2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPrepDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the context helper `h2Q3K1a2_fPrep_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1af_Wk_ge (oc S cnt : ℕ) : oc ≤ h2q3k1aWk oc S cnt := by
  unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc; omega

set_option maxHeartbeats 4000000 in
theorem h2q3k1afPrep_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1a2Addr) (P : Program)
    (hP : P[A.a4]? = some (h2q3k1afPrepBody (A.a4+1) (A.a4+2) (A.a4+4)))
    (hH : P[A.a4+1]? = some h2q3k1lHalf) (hW : P[A.a4+2]? = some l2gPwBody)
    (hB : P[A.a4+3]? = some l2gBitsBody) (hR : P[A.a4+4]? = some (l2f2RowsBody (A.a4+3))) :
    H2Q3K1a2FPrepSpec Q ps (1100*(ps.pairC+1)) A P := by
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o oc pr right hPre hd hWk hFl
  obtain ⟨hRec, hStd, hfr, hoc, hWW, hlow, hliv⟩ := hPre
  obtain ⟨ctx, fb, stop, rc, rp, f1, f2, f3, f4, f5, f6, hreg, hrc, hrows, hrp, hstop, hc14, hfb6,
    hr1rw, hrwr0, hr0fr⟩ := h2q3k1af_prep_facts hRec
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨g1, g2, g3, -, -, g6, g7, g8, g9, g10, g11, -⟩ := hrf
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hRec
  have hWkoc := h2q3k1af_Wk_ge oc (h2QSites x hp) o.D.count
  have tr : ∀ y c, y < oc → mem₀ y = c → mem y = c := fun y c hy h => by rw [hlow y hy]; exact h
  have hSL : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := rfl
  have hW34 := h2q3km_pow_le_W x hp hpn hsp 17 400 (by norm_num) (by norm_num)
  have hbig : ((2^(17*h2QSites x hp+400) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW34) hWW
  have hlt : ∀ n : ℕ, n ≤ 17*h2QSites x hp+400 → ((2^n : ℕ) : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn) hbig
  have hw : ((2^(mid x hp+outer x hp+1) : ℕ) : ℤ) ≤ lim.word := hlt _ (by omega)
  have h16 : (16 : ℤ) ≤ lim.word := by
    have := hlt 4 (by omega); simpa using this
  have h4L : ((4*(mid x hp+outer x hp)+4 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : 4*(mid x hp+outer x hp)+4 ≤ 2^(mid x hp+outer x hp+3) := by
      have := Nat.lt_two_pow_self (n := mid x hp+outer x hp+1)
      rw [pow_add]; omega
    exact le_trans (by exact_mod_cast h1) (hlt _ (by omega))
  have hspace : pr+5+((mid x hp+outer x hp)+1)+rc*((mid x hp+outer x hp)+2) ≤ lim.space := by
    have h1 : rc*((mid x hp+outer x hp)+2) ≤ ps.pairC*((mid x hp+outer x hp)+2) :=
      Nat.mul_le_mul_right _ hrc
    unfold h2q3k1a2FLen at hFl
    omega
  have hlow' : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  have hbl : o.r₀+10 ≤ oc := by omega
  have hprWk : oc ≤ pr := by omega
  have hm := h2q3k1afPrep_imeets (lim := lim) (P := P) (d := d) (p := A.a4) (pH := A.a4+1)
    (pW := A.a4+2) (pR := A.a4+4) (pB := A.a4+3) hP hH hW hR hB (by omega)
    (μ := mem) (r := live) (r0 := o.r₀) (side := if right then 1 else 0) (pr := pr) (rw := o.rw)
    (r1 := o.r₁) (ctx := ctx) (fb := fb) (Mid := mid x hp) (dsc := o.dsc)
    (L := mid x hp+outer x hp) (rc := rc) (rp := rp) (mask := fun q => siteMask (plan.sites q))
    (cN := fun q => if right then plan.capR q else plan.capL q)
    (cO := fun q => if right then plan.capL q else plan.capR q)
    (by cases right <;> simp)
    ⟨hlow' _ (by omega) _ g1, hliv g9⟩
    ⟨hlow' _ (by omega) _ f1.1, hliv f1.2⟩
    ⟨hlow' _ (by omega) _ f2.1, hliv f2.2⟩
    ⟨hlow' _ (by omega) _ f3.1, hliv f3.2⟩
    ⟨hlow' _ (by omega) _ f6.1, hliv f6.2⟩
    ⟨hlow' _ (by omega) _ g2, hliv g10⟩
    ⟨by rw [hlow' _ (by omega) _ g3]; simp [hSL]; ring, hliv g11⟩
    ⟨hlow' _ (by omega) _ f4.1, hliv f4.2⟩
    ⟨hlow' _ (by omega) _ f5.1, hliv f5.2⟩
    (by omega)
    (fun q hq => ⟨hlow' _ (by omega) _ (hrows q hq).1.1, hliv (hrows q hq).1.2⟩)
    (fun q => siteMask_lt' _)
    (fun q hq => by
      cases right
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.1.1, hliv (hrows q hq).2.1.2⟩ : _ ∧ _)
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.2.1, hliv (hrows q hq).2.2.2⟩ : _ ∧ _))
    (fun q hq => by
      cases right
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.2.1, hliv (hrows q hq).2.2.2⟩ : _ ∧ _)
      · simpa using (⟨hlow' _ (by omega) _ (hrows q hq).2.1.1, hliv (hrows q hq).2.1.2⟩ : _ ∧ _))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hspace hStd.space_le hw h16 h4L
  have e01 : ((if right = true then 1 else 0 : ℕ) : ℤ) = if right = true then 1 else 0 := by
    cases right <;> simp
  rw [e01] at hm
  refine hm.mono ?_ ?_
  · unfold h2q3k1afPrepTime
    rw [hSL]
    have h1 : rc*(32*(mid x hp+outer x hp)+100) ≤ ps.pairC*(32*(mid x hp+outer x hp)+100) :=
      Nat.mul_le_mul_right _ hrc
    generalize mid x hp+outer x hp = L at h1 ⊢
    generalize ps.pairC = c at h1 ⊢
    clear * - h1
    nlinarith [Nat.zero_le (c*L), Nat.zero_le L, Nat.zero_le (L*L), Nat.zero_le (c*(L*L))]
  · rintro ret μ' r' hpost
    refine ⟨fun y hy => ?_, hpost.2.1, h2q3k1af_ctxAt plan right hreg hpost⟩
    refine hpost.1 y ?_
    unfold h2q3k1a2FLen at hy
    have h1 : rc*((mid x hp+outer x hp)+2) ≤ ps.pairC*((mid x hp+outer x hp)+2) :=
      Nat.mul_le_mul_right _ hrc
    omega

/-- (F-4, proved) -/
theorem h2Q3K1a2_fPrep_done : type_of% @h2Q3K1a2_fPrep := fun Q ps =>
  ⟨1100*(ps.pairC+1), ⟨{
    lib := fun A => h2q3k1afPrepLib A.a4
    len := 5
    hlen := fun _ => rfl
    ent := ![0]
    spec := fun A P base hown hinst _ => by
      have h0 : A.a4 = base := by simpa using hown 0
      have e0 := hinst 0 (by simp [h2q3k1afPrepLib])
      have e1 := hinst 1 (by simp [h2q3k1afPrepLib])
      have e2 := hinst 2 (by simp [h2q3k1afPrepLib])
      have e3 := hinst 3 (by simp [h2q3k1afPrepLib])
      have e4 := hinst 4 (by simp [h2q3k1afPrepLib])
      simp only [h2q3k1afPrepLib, Nat.add_zero] at e0 e1 e2 e3 e4
      subst h0
      exact h2q3k1afPrep_spec Q ps A P (by simpa using e0) (by simpa using e1)
        (by simpa using e2) (by simpa using e3) (by simpa using e4) }⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `OracleLightHighDictionarySeedInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighDictionaryRawPowers_initialized
    {lim : Limits} {P : Program} {d t pPow : ℕ} {a b : State} {ready : Set ℤ}
    (hPow : P[pPow]? = some powTableBody)
    (h : Exec lim P d (selectorHighDictionaryRawPowersBody pPow) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawPowersBody pPow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 3) ∧
        oracleLightDenseSpan final (a.loc 1) (a.loc 3) ∧ oracleLightDenseSpan final (a.loc 2) (a.loc 4) := by
  unfold selectorHighDictionaryRawPowersBody at h ⊢
  cases h with | seq hA hTail =>
  cases hA with | call hArgsA hCodeA hDepthA hRunA =>
  rw [hPow,Option.some.injEq] at hCodeA
  cases hCodeA
  obtain ⟨rA,hTrackA,hSpanA⟩ := oracleLightPowTable_initialized (r := ready) hRunA
  cases hTail with | seq hB hC =>
  cases hB with | call hArgsB hCodeB hDepthB hRunB =>
  rw [hPow,Option.some.injEq] at hCodeB
  cases hCodeB
  obtain ⟨rB,hTrackB,hSpanB⟩ := oracleLightPowTable_initialized (r := rA) hRunB
  cases hC with | call hArgsC hCodeC hDepthC hRunC =>
  rw [hPow,Option.some.injEq] at hCodeC
  cases hCodeC
  obtain ⟨rC,hTrackC,hSpanC⟩ := oracleLightPowTable_initialized (r := rB) hRunC
  refine ⟨rC,.seq (.call hArgsA (by simp [OracleNativeExpressionReads]) hPow hDepthA hTrackA)
    (.seq (.call hArgsB (by simp [OracleNativeExpressionReads]) hPow hDepthB hTrackB)
      (.call hArgsC (by simp [OracleNativeExpressionReads]) hPow hDepthC hTrackC)),?_,?_,?_⟩
  · intro i hi hf
    have ht : ∀ j : ℤ, 0 ≤ j → j < a.loc 3 → a.loc 0+j ∈ rA := by
      simpa [frame,Expr.val] using hSpanA
    exact hTrackC.keeps (hTrackB.keeps (ht i hi hf))
  · intro i hi hf
    apply hTrackC.keeps
    have ht : ∀ j : ℤ, 0 ≤ j → j < a.loc 3 → a.loc 1+j ∈ rB := by
      simpa [frame,Expr.val,Function.update_of_ne] using hSpanB
    exact ht i hi hf
  · simpa [oracleLightDenseSpan,frame,Expr.val,Function.update_of_ne] using hSpanC

theorem oracleLightHighDictionaryRawRow_initialized
    {lim : Limits} {P : Program} {d t pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowBody pDecode) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowBody pDecode)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowBody at h ⊢
  cases h with | seq hLeft hRight =>
  cases hLeft with | call hArgA hCodeA hDepthA hRunA =>
  rw [hDecode,Option.some.injEq] at hCodeA
  cases hCodeA
  obtain ⟨rA,hTrackA,hSpanA⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hMod hQuot hRunA
    (by simpa [frame,Expr.val] using hPowers) (by simpa [frame,Expr.val] using hA)
  cases hRight with | call hArgB hCodeB hDepthB hRunB =>
  rw [hDecode,Option.some.injEq] at hCodeB
  cases hCodeB
  have hP' : oracleLightDenseSpan rA (a.loc 8) (a.loc 9) := fun i hi hN => hTrackA.keeps (hPowers i hi hN)
  have hB' : oracleLightDenseSpan rA (a.loc 4) (a.loc 0) := fun i hi hN => hTrackA.keeps (hB i hi hN)
  obtain ⟨rB,hTrackB,hSpanB⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hMod hQuot hRunB
    (by simpa [frame,Expr.val,Function.update_of_ne] using hP')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hB')
  refine ⟨rB,.seq (.call hArgA (by simp [OracleNativeExpressionReads]) hDecode hDepthA hTrackA)
    (.call hArgB (by simp [OracleNativeExpressionReads]) hDecode hDepthB hTrackB),?_⟩
  have hFirst : oracleLightDenseSpan rA (a.loc 10) (a.loc 0) := by
    simpa [frame,Expr.val] using hSpanA
  have hSecond : oracleLightDenseSpan rB (a.loc 10+a.loc 0) (a.loc 0) := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne] using hSpanB
  intro i hi hEnd
  by_cases hlt : i < a.loc 0
  · exact hTrackB.keeps (hFirst i hi hlt)
  · have hadd : a.loc 10+a.loc 0+(i-a.loc 0) = a.loc 10+i := by omega
    rw [← hadd]
    exact hSecond (i-a.loc 0) (by omega) (by omega)


private def dictionaryInnerArgs : List Expr :=
  [v 0,v 1,v 11,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10 +' (v 0 +' v 0) *' v 11]

private theorem dictionaryInnerLoop_initialized
    {lim : Limits} {P : Program} {d t pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {s : Stmt} {a b origin : State} {known ready : Set ℤ}
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 11 <' v 2)
      (.seq (.call pRow dictionaryInnerArgs 12) (.set 11 (v 11 +' k 1))))
    (hSame : ∀ i, i ≠ 11 → i ≠ 12 → a.loc i = origin.loc i)
    (hKnown : known ⊆ ready)
    (hP : oracleLightDenseSpan known (origin.loc 8) (origin.loc 9))
    (hA : oracleLightDenseSpan known (origin.loc 3) (origin.loc 0))
    (hB : oracleLightDenseSpan known (origin.loc 4) (origin.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 11 ≤ j → j < origin.loc 2 →
        oracleLightDenseSpan final (origin.loc 10+(origin.loc 0+origin.loc 0)*j)
          (origin.loc 0+origin.loc 0) := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hStop =>
    cases hCode
    refine ⟨ready,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    have hStop' : ¬ a.loc 11 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hSame 2 (by decide) (by decide)] using hStop
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 11 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hSame 2 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs hEntry hDepth hRun =>
    rw [hr,Option.some.injEq] at hEntry
    cases hEntry
    obtain ⟨after,hTrack,hSpan⟩ := oracleLightHighDictionaryRawRow_initialized hc hg hd hm hq hRun
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 8) (origin.loc 9) from
        fun i hi he => hKnown (hP i hi he)))
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 3) (origin.loc 0) from
        fun i hi he => hKnown (hA i hi he)))
      (by simpa [dictionaryInnerArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0) from
        fun i hi he => hKnown (hB i hi he)))
    cases hInc with | set hSafe =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := after) rfl
      (by intro i hi h12; simp [Function.update_of_ne,hi,h12,hSame])
      (hKnown.trans hTrack.keeps)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs (by simp [dictionaryInnerArgs,OracleNativeExpressionReads]) hr hDepth hTrack)
        (.set hSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hEnd i hi he
    by_cases hj' : j = a.loc 11
    · subst j
      apply hTail'.keeps
      have hCur : oracleLightDenseSpan after (origin.loc 10+(origin.loc 0+origin.loc 0)*a.loc 11)
          (origin.loc 0+origin.loc 0) := by
        simpa [dictionaryInnerArgs,frame,Expr.val,Op.eval,hSame] using hSpan
      exact hCur i hi he
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hEnd i hi he
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawRowsInner_initialized
    {lim : Limits} {P : Program} {d t pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowsInnerBody pRow) a b t)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowsInnerBody pRow)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
        oracleLightDenseSpan final (a.loc 10+(a.loc 0+a.loc 0)*j) (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowsInnerBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := dictionaryInnerLoop_initialized hr hc hg hd hm hq hLoop
    rfl (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) Set.Subset.rfl hP hA hB
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩

private def dictionaryOuterArgs : List Expr :=
  [v 0,v 11,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10 +' ((v 0 +' v 0) *' v 2) *' v 11]

private theorem dictionaryOuterLoop_initialized
    {lim : Limits} {P : Program} {d t pInner pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {s : Stmt} {a b origin : State} {known ready : Set ℤ}
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 11 <' v 1)
      (.seq (.call pInner dictionaryOuterArgs 12) (.set 11 (v 11 +' k 1))))
    (hSame : ∀ i, i ≠ 11 → i ≠ 12 → a.loc i = origin.loc i)
    (hKnown : known ⊆ ready)
    (hP : oracleLightDenseSpan known (origin.loc 8) (origin.loc 9))
    (hA : oracleLightDenseSpan known (origin.loc 3) (origin.loc 0))
    (hB : oracleLightDenseSpan known (origin.loc 4) (origin.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 11 ≤ j → j < origin.loc 1 →
        ∀ k : ℤ, 0 ≤ k → k < origin.loc 2 →
          oracleLightDenseSpan final
            (origin.loc 10+((origin.loc 0+origin.loc 0)*origin.loc 2)*j+(origin.loc 0+origin.loc 0)*k)
            (origin.loc 0+origin.loc 0) := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hStop =>
    cases hCode
    refine ⟨ready,.whileFalse hs hStop ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    have hStop' : ¬ a.loc 11 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hSame 1 (by decide) (by decide)] using hStop
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 11 < origin.loc 1 := by
      simpa [Cond.Holds,Expr.val,hSame 1 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs hEntry hDepth hRun =>
    rw [hn,Option.some.injEq] at hEntry
    cases hEntry
    obtain ⟨after,hTrack,hSpan⟩ := oracleLightHighDictionaryRawRowsInner_initialized hr hc hg hd hm hq hRun
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 8) (origin.loc 9) from
        fun i hi he => hKnown (hP i hi he)))
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 3) (origin.loc 0) from
        fun i hi he => hKnown (hA i hi he)))
      (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using (show oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0) from
        fun i hi he => hKnown (hB i hi he)))
    cases hInc with | set hSafe =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := after) rfl
      (by intro i hi h12; simp [Function.update_of_ne,hi,h12,hSame])
      (hKnown.trans hTrack.keeps)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs (by simp [dictionaryOuterArgs,OracleNativeExpressionReads]) hn hDepth hTrack)
        (.set hSafe ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hEnd k hk hK i hi he
    by_cases hj' : j = a.loc 11
    · subst j
      apply hTail'.keeps
      have hCur : oracleLightDenseSpan after
          (origin.loc 10+((origin.loc 0+origin.loc 0)*origin.loc 2)*a.loc 11+
            (origin.loc 0+origin.loc 0)*k) (origin.loc 0+origin.loc 0) := by
        have hK' := hSpan k hk
        simpa [dictionaryOuterArgs,frame,Expr.val,Op.eval,hSame] using
          hK' (by simpa [dictionaryOuterArgs,frame,Expr.val,hSame] using hK)
      exact hCur i hi he
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hEnd k hk hK i hi he
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawRows_initialized
    {lim : Limits} {P : Program} {d t pInner pRow pDecode pDigit pDiv pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighDictionaryRawRowsBody pInner) a b t)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawRowsBody pInner)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 1 → ∀ k : ℤ, 0 ≤ k → k < a.loc 2 →
        oracleLightDenseSpan final (a.loc 10+((a.loc 0+a.loc 0)*a.loc 2)*j+(a.loc 0+a.loc 0)*k)
          (a.loc 0+a.loc 0) := by
  unfold selectorHighDictionaryRawRowsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := dictionaryOuterLoop_initialized hn hr hc hg hd hm hq hLoop
    rfl (origin := a) (known := ready) (ready := ready)
    (by intro i hi _; simp [Function.update_of_ne,hi]) Set.Subset.rfl hP hA hB
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩


/-- The two radix tables and binary table are initialized by the native
entry before any downstream call can read them. -/
theorem oracleLightHighDictionarySeedPowered_initialized
    {lim : Limits} {P : Program} {d t pPowers pPrepared pPow : ℕ}
    {a b : State} {ready : Set ℤ} {prepared : Stmt}
    (hPowers : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some prepared)
    (h : Exec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared) a b t)
    (hCore : ∀ start out work live, ready ⊆ live →
      (∀ i, i < 20 → start.loc i = a.loc i) →
      Exec lim P (d+1) prepared start out work →
      oracleLightDenseSpan live (start.loc 3) (start.loc 0) →
      oracleLightDenseSpan live (start.loc 4) (start.loc 0) →
      oracleLightDenseSpan live (start.loc 8) (a.loc 20) →
      ∃ final, OracleNativeInitializedExec lim P (d+1) prepared start out work live final ∧
        oracleLightDenseSpan final (start.loc 11) (start.loc 12)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  unfold selectorHighDictionarySeedPoweredBody at h ⊢
  cases h with | seq hSetup hCoreCall =>
  cases hSetup with | call hArgs hCode hDepth hRun =>
  rw [hPowers,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hA,hB,hC⟩ :=
    oracleLightHighDictionaryRawPowers_initialized (ready := ready) hPow hRun
  cases hCoreCall with | call hArgs' hCode' hDepth' hRun' =>
  rw [hPrepared,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hCore _ _ _ live hTrack.keeps (by
      intro i hi
      interval_cases i <;> simp [frame,Expr.val,Function.update_of_ne]) hRun' 
    (by simpa [frame,Expr.val,Function.update_of_ne] using hA)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hB)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hC)
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hPowers hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hPrepared hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩


/-- The two nested loops write a single row-major digit tape. -/
theorem oracleLightHighDictionaryRows_flatten
    {ready : Set ℤ} {base stride first second : ℤ} (hSecond : 0 < second)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < first → ∀ j : ℤ, 0 ≤ j → j < second →
      oracleLightDenseSpan ready (base+(stride*second)*i+stride*j) stride) :
    ∀ i : ℤ, 0 ≤ i → i < first*second →
      oracleLightDenseSpan ready (base+stride*i) stride := by
  intro i hi hEnd
  have hQ : 0 ≤ i/second := Int.ediv_nonneg hi hSecond.le
  have hQL : i/second < first := (Int.ediv_lt_iff_lt_mul hSecond).2 hEnd
  have hR := Int.emod_nonneg i hSecond.ne'
  have hRL := Int.emod_lt_of_pos i hSecond
  have hE := Int.emod_add_ediv_mul i second
  have hAddr : base+(stride*second)*(i/second)+stride*(i%second) = base+stride*i := by
    calc
      _ = base+stride*(i%second+second*(i/second)) := by ring
      _ = base+stride*i := congrArg (fun x : ℤ => base+stride*x) (by simpa only [mul_comm second] using hE)
  rw [← hAddr]
  exact hRows (i/second) hQ hQL (i%second) hR hRL

/-- Generated digit rows initialize all map words before seed scatter. -/
theorem oracleLightHighDictionarySeedMapped_initialized
    {lim : Limits} {P : Program} {d t pMap pPack pScatter : ℕ}
    {a b : State} {ready : Set ℤ} {scatter : Stmt}
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some scatter)
    (h : Exec lim P d (selectorHighDictionarySeedMappedBody pMap pScatter) a b t)
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 5+a.loc 6*i) (a.loc 6))
    (hRunScatter : ∀ start out work live, ready ⊆ live →
      start.loc 2 = a.loc 2 → start.loc 3 = a.loc 3 →
      oracleLightDenseSpan live (start.loc 4) (start.loc 2) →
      Exec lim P (d+1) scatter start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) scatter start out work live final ∧
        oracleLightDenseSpan final (start.loc 0) (start.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedMappedBody pMap pScatter)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 1) := by
  unfold selectorHighDictionarySeedMappedBody at h ⊢
  cases h with | seq hCallMap hCallScatter =>
  cases hCallMap with | call hArgs hCode hDepth hRun =>
  rw [hMap,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hMapReady⟩ := selectorHighDictionarySeedMap_initialized hPack hRun
    (by simpa [frame,Expr.val] using hRows)
  cases hCallScatter with | call hArgs' hCode' hDepth' hRun' =>
  rw [hScatter,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hRunScatter _ _ _ live hTrack.keeps
    (by simp [frame,Expr.val,Function.update_of_ne]) (by simp [frame,Expr.val,Function.update_of_ne])
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMapReady) hRun'
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hMap hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hScatter hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩


/-- Track raw rows and then invoke the real map/scatter program. -/
theorem oracleLightHighDictionarySeedRaw_initialized
    {lim : Limits} {P : Program}
    {d t pRows pSeed pInner pRow pDecode pDigit pDiv pMod pQuot pMap pPack pScatter : ℕ}
    {a b : State} {ready : Set ℤ} {scatter : Stmt}
    (hRows : P[pRows]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some scatter)
    (h : Exec lim P d (selectorHighDictionarySeedRawBody pRows pSeed) a b t)
    (hP : oracleLightDenseSpan ready (a.loc 8) (a.loc 9))
    (hA : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hB : oracleLightDenseSpan ready (a.loc 4) (a.loc 0))
    (hRight : 0 < a.loc 2) (hCount : a.loc 13 = a.loc 1*a.loc 2)
    (hStride : a.loc 16 = a.loc 0+a.loc 0)
    (hRunScatter : ∀ start out work live, ready ⊆ live →
      start.loc 2 = a.loc 13 → start.loc 3 = a.loc 14 →
      (∀ j : ℤ, 0 ≤ j → j < a.loc 13 → oracleLightDenseSpan live (a.loc 10+a.loc 16*j) (a.loc 16)) →
      oracleLightDenseSpan live (start.loc 4) (start.loc 2) →
      Exec lim P (d+2) scatter start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) scatter start out work live final ∧
        oracleLightDenseSpan final (start.loc 0) (start.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedRawBody pRows pSeed)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  unfold selectorHighDictionarySeedRawBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hRows,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hRowsReady⟩ := oracleLightHighDictionaryRawRows_initialized
    hn hr hc hg hd hm hq hRun (by simpa [frame,Expr.val] using hP)
    (by simpa [frame,Expr.val] using hA) (by simpa [frame,Expr.val] using hB)
  have hFlat := oracleLightHighDictionaryRows_flatten hRight
    (by simpa [frame,Expr.val] using hRowsReady)
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hSeed,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := oracleLightHighDictionarySeedMapped_initialized
    hMap hPack hScatter hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne,hCount,hStride] using hFlat)
    (fun start out work r hLive hN hBase => hRunScatter start out work r
      (hTrack.keeps.trans hLive)
      (by simpa [frame,Expr.val,Function.update_of_ne] using hN)
      (by simpa [frame,Expr.val,Function.update_of_ne] using hBase)
      (by
        intro j hj hj'
        rw [hStride]
        exact fun i hi hi' => hLive (hFlat j hj (by rwa [← hCount]) i hi hi')))
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRows hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hSeed hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighDictionarySeedBuffers` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- A weighted descriptor record has seven freshly initialized words. -/
theorem oracleLightHighOperandRecord_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighOperandRecordBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighOperandRecordBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 7 := by
  change Exec lim P d (selectorArenaEmit (v 0) 0 ([1,2,3,4,5,6,7].map v)) a b t at h
  obtain ⟨final,ht,hs⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  exact ⟨final,ht,by simpa [oracleLightDenseSpan,Expr.val] using hs⟩

private def seedDescriptorArgs : List Expr :=
  [v 0 +' k 7 *' v 8,v 9 +' v 4 *' v 2,v 9 +' (k 1 -' v 4) *' v 2,v 2,v 4,v 5,v 6,v 7]

private def seedDescriptorStep (pRecord : ℕ) : Stmt :=
  .set 9 (v 1 +' (v 2 +' v 2) *' v 8) ;;
  .call pRecord seedDescriptorArgs 10

private theorem seedDescriptorLoop_initialized
    {lim : Limits} {P : Program} {d t pRecord : ℕ} {s : Stmt} {a b origin : State}
    {ready : Set ℤ}
    (he : P[pRecord]? = some selectorHighOperandRecordBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 8 <' v 3) (.seq (seedDescriptorStep pRecord) (.set 8 (v 8 +' k 1))))
    (hLoc : a.loc 0 = origin.loc 0 ∧ a.loc 3 = origin.loc 3) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      ∀ j : ℤ, a.loc 8 ≤ j → j < origin.loc 3 →
        oracleLightDenseSpan final (origin.loc 0+7*j) 7 := by
  induction h generalizing ready with
  | @whileFalse _ a _ _ hs hf =>
    cases hCode
    have hStop : ¬ a.loc 8 < origin.loc 3 := by simpa [Cond.Holds,Expr.val,hLoc.2] using hf
    refine ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩,?_⟩
    intro j hj hEnd
    omega
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    cases hStep with | seq hFirst hInc =>
    unfold seedDescriptorStep at hFirst
    cases hFirst with | seq hSet hCall =>
    cases hSet with | set hSafe =>
    cases hCall with | call hArgs hC hDepth hRun =>
    rw [he,Option.some.injEq] at hC
    cases hC
    obtain ⟨live,hTrack,hSpan⟩ := oracleLightHighOperandRecord_initialized (ready := ready) hRun
    cases hInc with | set hNext =>
    obtain ⟨final,hTail',hRest⟩ := ihTail (ready := live) rfl
      (by simpa [Function.update_of_ne] using hLoc)
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.seq (.set hSafe (by simp [OracleNativeExpressionReads]))
        (.call hArgs (by simp [OracleNativeExpressionReads,seedDescriptorArgs]) he hDepth hTrack))
        (.set hNext ⟨trivial,trivial⟩)) hTail',?_⟩
    intro j hlo hend
    by_cases hEq : j = a.loc 8
    · subst j
      intro off ho hb
      apply hTail'.keeps
      have hS : oracleLightDenseSpan live (origin.loc 0+7*a.loc 8) 7 := by
        simpa [frame,Expr.val,Op.eval,seedDescriptorArgs,Function.update_of_ne,hLoc.1] using hSpan
      exact hS off ho hb
    · exact hRest j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hend
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionaryRawDescriptors_initialized
    {lim : Limits} {P : Program} {d t pRecord : ℕ} {a b : State} {ready : Set ℤ}
    (he : P[pRecord]? = some selectorHighOperandRecordBody)
    (h : Exec lim P d (selectorHighDictionaryRawDescriptorsBody pRecord) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionaryRawDescriptorsBody pRecord)
      a b t ready final ∧ ∀ j : ℤ, 0 ≤ j → j < a.loc 3 →
        oracleLightDenseSpan final (a.loc 0+7*j) 7 := by
  unfold selectorHighDictionaryRawDescriptorsBody Stmt.for at h ⊢
  cases h with | seq hFirst hRet =>
  cases hFirst with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hSpan⟩ := seedDescriptorLoop_initialized he hLoop rfl
    (origin := a) (ready := ready) (by simp [Function.update_of_ne])
  exact ⟨final,.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial),
    by simpa [Expr.val] using hSpan⟩


private def seedReadExpressions : List Expr := (List.range 7).map (fun i => M (v 3 +' k i))

def oracleLightSeedDescriptorState (mem : ℕ → ℤ) (base row : ℤ) : State :=
  ⟨frame ((List.range 7).map fun (i : ℕ) => mem (base+7*row+(i : ℤ)).toNat),mem⟩

/-- Load the seven initialized descriptor cells, run the physical reader,
and initialize the selected seed cell. -/
theorem oracleLightHighDictionaryReadJob_initialized
    {lim : Limits} {P : Program} {d t pOperand : ℕ} {a b : State} {ready : Set ℤ}
    {operand : Stmt}
    (he : P[pOperand]? = some operand)
    (h : Exec lim P d (walshWeightedReadJobBody pOperand) a b t)
    (hWords : oracleLightDenseSpan ready (a.loc 0+7*a.loc 1) 7)
    (hOperand : ∀ start out work,
      Exec lim P (d+1) operand start out work →
      start = oracleLightSeedDescriptorState a.mem (a.loc 0) (a.loc 1) →
      ∃ final, OracleNativeInitializedExec lim P (d+1) operand start out work ready final) :
    ∃ final, OracleNativeInitializedExec lim P d (walshWeightedReadJobBody pOperand) a b t ready final ∧
      a.loc 2 ∈ final := by
  change Exec lim P d (.seq (.set 3 (v 0 +' k 7 *' v 1))
    (.seq (.call pOperand seedReadExpressions 4) (.seq (.store (v 2) (v 4)) (.set 0 (k 0))))) a b t at h
  cases h with | seq hSet hTail =>
  cases hSet with | set hSetSafe =>
  cases hTail with | seq hCall hTail =>
  cases hCall with | call hArgs hCode hDepth hRun =>
  rw [he,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := hOperand _ _ _ hRun (by
    simp [oracleLightSeedDescriptorState,seedReadExpressions,List.map_map,Function.comp_def,
      Expr.val,Op.eval])
  cases hTail with | seq hStore hRet =>
  cases hStore with | store ha hv hAddr =>
  cases hRet with | set hRetSafe =>
  refine ⟨insert (a.loc 2) live,
    .seq (.set hSetSafe (by simp [OracleNativeExpressionReads])) (.seq (.call hArgs ?_ he hDepth hTrack) ?_),
    Set.mem_insert _ _⟩
  · intro arg harg
    change arg ∈ seedReadExpressions at harg
    simp only [seedReadExpressions,List.mem_map,List.mem_range] at harg
    obtain ⟨i,hi,rfl⟩ := harg
    change _ ∧ _
    refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hWords i (by positivity) (by exact_mod_cast hi)
  · have hWrite := OracleNativeInitializedExec.store (r := live) (P := P) (d := d) ha hv hAddr trivial trivial
    exact .seq hWrite (.set hRetSafe trivial)


/-- The real descriptor launch gives the raw seed all initialized reader records. -/
theorem oracleLightHighDictionarySeedPrepared_initialized
    {lim : Limits} {P : Program} {d t pDesc pRecord pSeedRaw : ℕ}
    {a b : State} {ready : Set ℤ} {raw : Stmt}
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pSeedRaw]? = some raw)
    (h : Exec lim P d (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw) a b t)
    (hRunRaw : ∀ start out work live, ready ⊆ live →
      (∀ i, i < 17 → start.loc i = a.loc i) →
      (∀ j : ℤ, 0 ≤ j → j < start.loc 13 →
        oracleLightDenseSpan live (start.loc 14+7*j) 7) →
      Exec lim P (d+1) raw start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) raw start out work live final ∧
        oracleLightDenseSpan final (start.loc 11) (start.loc 12)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPreparedRecordsBody pDesc pSeedRaw)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  unfold selectorHighDictionarySeedPreparedRecordsBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hArgs hCode hDepth hRun =>
  rw [hDesc,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack,hReady⟩ := oracleLightHighDictionaryRawDescriptors_initialized
    (ready := ready) hRecord hRun
  cases hSecond with | call hArgs' hCode' hDepth' hRun' =>
  rw [hRaw,Option.some.injEq] at hCode'
  cases hCode'
  obtain ⟨final,hTrack',hOut⟩ := hRunRaw _ _ _ live hTrack.keeps
    (by intro i hi; interval_cases i <;> simp [frame,Expr.val,Function.update_of_ne])
    (by simpa [frame,Expr.val,Function.update_of_ne] using hReady) hRun'
  exact ⟨final,.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hDesc hDepth hTrack)
    (.call hArgs' (by simp [OracleNativeExpressionReads]) hRaw hDepth' hTrack'),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩


private def seedScatterArgs : List Expr := [v 3,v 5,v 0 +' M (v 4 +' v 5)]

/-- Machine state passed to the weighted reader for a live descriptor row. -/


private theorem seedScatterLoop_initialized
    {lim : Limits} {P : Program} {d t pRead pOperand : ℕ} {s operand : Stmt}
    {a b origin : State} {known ready : Set ℤ}
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.seq (.call pRead seedScatterArgs 6) (.set 5 (v 5 +' k 1))))
    (hLoc : ∀ i, i ≠ 5 → i ≠ 6 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 5) (hKnown : known ⊆ ready)
    (hMap : oracleLightDenseSpan known (origin.loc 4) (origin.loc 2))
    (hWords : ∀ j : ℤ, 0 ≤ j → j < origin.loc 2 →
      oracleLightDenseSpan known (origin.loc 3+7*j) 7)
    (hPhysical : ∀ j : ℤ, 0 ≤ j → j < origin.loc 2 →
      ∀ mem out work live, known ⊆ live →
      let start := oracleLightSeedDescriptorState mem (origin.loc 3) j
      Exec lim P (d+2) operand start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) operand start out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final := by
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨ready,.whileFalse hs hf ⟨trivial,trivial⟩⟩
  | @whileTrue dep a mid _ _ _ _ _ hs hOn hStep hTail _ ihTail =>
    cases hCode
    have hj : a.loc 5 < origin.loc 2 := by
      simpa [Cond.Holds,Expr.val,hLoc 2 (by decide) (by decide)] using hOn
    cases hStep with | seq hCall hInc =>
    cases hCall with | call hArgs he hDepth hRun =>
    rw [hRead,Option.some.injEq] at he
    cases he
    obtain ⟨live,hTrack,_⟩ := oracleLightHighDictionaryReadJob_initialized hOperand hRun
      (by
        have hW : oracleLightDenseSpan ready (origin.loc 3+7*a.loc 5) 7 :=
          fun i hi hj' => hKnown (hWords _ hStart hj i hi hj')
        simpa [seedScatterArgs,frame,Expr.val,hLoc] using hW)
      (fun start out work ht hReadWords => by
        have hEq : start = oracleLightSeedDescriptorState a.mem (origin.loc 3) (a.loc 5) := by
          simpa [seedScatterArgs,frame,Expr.val,hLoc] using hReadWords
        rw [hEq] at ht ⊢
        exact hPhysical _ hStart hj _ _ _ _ hKnown ht)
    cases hInc with | set hSafe =>
    obtain ⟨final,hRest⟩ := ihTail (ready := live) rfl
      (by intro i hi h6; simp [Function.update_of_ne,hi,h6,hLoc])
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      (hKnown.trans hTrack.keeps) hPhysical
    refine ⟨final,.whileTrue hs hOn ⟨trivial,trivial⟩
      (.seq (.call hArgs ?_ hRead hDepth hTrack) (.set hSafe ⟨trivial,trivial⟩)) hRest⟩
    have hCell : a.loc 4+a.loc 5 ∈ ready := by
      rw [hLoc 4 (by decide) (by decide)]
      exact hKnown (hMap _ hStart hj)
    simp [seedScatterArgs,OracleNativeExpressionReads,Expr.val,Op.eval,hCell]
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighDictionarySeedScatter_initialized
    {lim : Limits} {P : Program} {d t pFill pRead pOperand : ℕ} {a b : State}
    {ready : Set ℤ} {operand : Stmt}
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d (selectorHighDictionarySeedScatterBody pFill pRead) a b t)
    (hMap : oracleLightDenseSpan ready (a.loc 4) (a.loc 2))
    (hWords : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 3+7*j) 7)
    (hPhysical : ∀ j : ℤ, 0 ≤ j → j < a.loc 2 →
      ∀ mem out work live, ready ⊆ live →
      let start := oracleLightSeedDescriptorState mem (a.loc 3) j
      Exec lim P (d+2) operand start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) operand start out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedScatterBody pFill pRead)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 1) := by
  unfold selectorHighDictionarySeedScatterBody Stmt.for at h ⊢
  cases h with | seq hFillCall hRest =>
  obtain ⟨live,hFillTrack,hOutput⟩ := oracleLightFillCall_initialized (r := ready) hFill hFillCall (by
    simp [OracleNativeExpressionReads])
  cases hFillCall with | call hFArgs hFCode hFDepth hFRun =>
  cases hRest with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack⟩ := seedScatterLoop_initialized hRead hOperand hLoop rfl
    (origin := a) (known := ready) (ready := live)
    (by intro i hi h6; simp [Function.update_of_ne,hi,h6]) (by simp [Expr.val])
    hFillTrack.keeps hMap hWords hPhysical
  have hSpan : oracleLightDenseSpan live (a.loc 0) (a.loc 1) := by
    simpa [oracleLightDenseSpan,frame,Expr.val] using hOutput
  exact ⟨final,.seq hFillTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),
    fun i hi hj => hTrack.keeps (hSpan i hi hj)⟩


/-- Native tracking for the full powered seed. The callback is restricted
to actual live descriptor rows and sees the exact reader call frame. -/
theorem oracleLightHighDictionaryPoweredSeedPipeline_initialized
    {lim : Limits} {P : Program}
    {d t pPowers pPrepared pPow pDesc pRecord pRaw pRows pSeed pInner pRow pDecode
      pDigit pDiv pMod pQuot pMap pPack pScatter pFill pRead pOperand : ℕ}
    {a b : State} {ready : Set ℤ} {operand : Stmt}
    (hPowers : P[pPowers]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hPrepared : P[pPrepared]? = some (selectorHighDictionarySeedPreparedRecordsBody pDesc pRaw))
    (hDesc : P[pDesc]? = some (selectorHighDictionaryRawDescriptorsBody pRecord))
    (hRecord : P[pRecord]? = some selectorHighOperandRecordBody)
    (hRaw : P[pRaw]? = some (selectorHighDictionarySeedRawBody pRows pSeed))
    (hRows : P[pRows]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hn : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hr : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hc : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hg : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hSeed : P[pSeed]? = some (selectorHighDictionarySeedMappedBody pMap pScatter))
    (hMap : P[pMap]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hScatter : P[pScatter]? = some (selectorHighDictionarySeedScatterBody pFill pRead))
    (hFill : P[pFill]? = some fillBody)
    (hRead : P[pRead]? = some (walshWeightedReadJobBody pOperand))
    (hOperand : P[pOperand]? = some operand)
    (h : Exec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared) a b t)
    (hLimits : a.loc 9 ≤ a.loc 20 ∧ 0 < a.loc 2 ∧ a.loc 13 = a.loc 1*a.loc 2 ∧
      a.loc 16 = a.loc 0+a.loc 0)
    (hPhysical : ∀ j : ℤ, 0 ≤ j → j < a.loc 13 → ∀ mem out work live,
      let start := oracleLightSeedDescriptorState mem (a.loc 14) j
      ready ⊆ live →
      oracleLightDenseSpan live (a.loc 8) (a.loc 20) →
      oracleLightDenseSpan live (a.loc 10+a.loc 16*j) (a.loc 16) →
      Exec lim P (d+6) operand start out work →
      ∃ final, OracleNativeInitializedExec lim P (d+6) operand start out work live final) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighDictionarySeedPoweredBody pPowers pPrepared)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 11) (a.loc 12) := by
  refine oracleLightHighDictionarySeedPowered_initialized hPowers hPow hPrepared h ?_
  intro stage out work live hReady hStage hRun hA hB hBin
  refine oracleLightHighDictionarySeedPrepared_initialized hDesc hRecord hRaw hRun ?_
  intro rawStart rawOut rawWork rawLive hKeep hRawLoc hRecords hRawRun
  have hlo (i : ℕ) (hi : i < 17) : rawStart.loc i = a.loc i :=
    (hRawLoc i hi).trans (hStage i (by omega))
  have hPRaw : oracleLightDenseSpan rawLive (rawStart.loc 8) (rawStart.loc 9) := by
    intro i hi he
    rw [hRawLoc 8 (by decide)]
    exact hKeep (hBin i hi (he.trans_le (by
      rw [hlo 9 (by decide)]
      exact hLimits.1)))
  have hARaw : oracleLightDenseSpan rawLive (rawStart.loc 3) (rawStart.loc 0) := by
    rw [hRawLoc 3 (by decide),hRawLoc 0 (by decide)]
    exact fun i hi he => hKeep (hA i hi he)
  have hBRaw : oracleLightDenseSpan rawLive (rawStart.loc 4) (rawStart.loc 0) := by
    rw [hRawLoc 4 (by decide),hRawLoc 0 (by decide)]
    exact fun i hi he => hKeep (hB i hi he)
  have hRight : 0 < rawStart.loc 2 := by simpa [hlo 2 (by decide)] using hLimits.2.1
  have hCountEq : rawStart.loc 13 = rawStart.loc 1*rawStart.loc 2 := by
    simpa [hlo 13 (by decide),hlo 1 (by decide),hlo 2 (by decide)] using hLimits.2.2.1
  have hStride : rawStart.loc 16 = rawStart.loc 0+rawStart.loc 0 := by
    simpa [hlo 16 (by decide),hlo 0 (by decide)] using hLimits.2.2.2
  suffices hTracked : ∃ final, OracleNativeInitializedExec lim P (d+2)
      (selectorHighDictionarySeedRawBody pRows pSeed) rawStart rawOut rawWork rawLive final ∧
      oracleLightDenseSpan final (rawStart.loc 11) (rawStart.loc 12) by
    obtain ⟨final,hTrack,hSpan⟩ := hTracked
    exact ⟨final,hTrack,by simpa [hRawLoc 11 (by decide),hRawLoc 12 (by decide)] using hSpan⟩
  refine oracleLightHighDictionarySeedRaw_initialized hRows hn hr hc hg hd hm hq
    hSeed hMap hPack hScatter hRawRun hPRaw hARaw hBRaw hRight hCountEq hStride ?_
  intro start result spent r hWithin hCount hBase hDigitRows hRanks hGo
  refine oracleLightHighDictionarySeedScatter_initialized hFill hRead hOperand hGo hRanks ?_ ?_
  · intro j hj he i hi hEnd
    rw [hBase]
    exact hWithin (hRecords j hj (he.trans_eq hCount) i hi hEnd)
  · intro j hj he mem result spent s hAdvance reader hReader
    have hCount' := hCount.trans (hlo 13 (by decide))
    have hBase' := hBase.trans (hlo 14 (by decide))
    change Exec lim P (d+6) operand (oracleLightSeedDescriptorState mem (start.loc 3) j) result spent at hReader
    change ∃ final, OracleNativeInitializedExec lim P (d+6) operand
      (oracleLightSeedDescriptorState mem (start.loc 3) j) result spent s final
    rw [hBase'] at hReader ⊢
    refine hPhysical j hj (he.trans_eq hCount') mem result spent s
      (hReady.trans (hKeep.trans (hWithin.trans hAdvance))) ?_ ?_ hReader
    · rw [← hStage 8 (by decide)]
      exact fun i hi hi' => hAdvance (hWithin (hKeep (hBin i hi hi')))
    · have hs := hDigitRows j hj (he.trans_eq hCount)
      rw [hlo 10 (by decide),hlo 16 (by decide)] at hs
      exact fun i hi hi' => hAdvance (hs i hi hi')

end APSPResearch

end

/-! ### merged from `OracleLightConcreteOperandInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate

/-- The weighted Cartesian reader's actual guard authenticates the
accepted mask against the initialized catalog, before any lookup runs. -/
theorem oracleLightSelectorLowConcreteOperand_fromReaderTables_initialized
    {lim : Limits} {P : Program}
    {d t entry normalPtr oppositePtr M k weightPowers ctx maskCtx levels count keys maskPowers payload
      gamma xi band route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    {sourceGates : Bool} (C : SelectorLowConcreteOperandCode P entry sourceGates)
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4)
    (hDepth : d+4 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hMaskFit : maskCtx+5 ≤ lim.space)
    (hCtxFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : (4 : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hMono : ∀ a b, a ≤ b → b < count → μ (keys+a) ≤ μ (keys+b))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space) (hPowers : maskPowers+levels ≤ lim.space)
    (hPow : ∀ a < levels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hKeysFit : ∀ a < count, |μ (keys+a)| ≤ lim.word)
    (hPayFit : ∀ a < count, |μ (payload+a)| ≤ lim.word)
    (hSound : ∀ a < count, ∃ Q : ↥good, μ (keys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ a < count, μ (keys+a) = selectorFiniteMaskKey Q.val.val)
    (hNormalLive : OracleWalshInitializedRange r normalPtr (M+k : ℕ))
    (hOppositeLive : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hWeightLive : OracleWalshInitializedRange r weightPowers (M+k+1 : ℕ))
    (hReaderContextLive : OracleWalshInitializedRange r ctx 43)
    (hMaskContextLive : OracleWalshInitializedRange r maskCtx 5)
    (hKeysLive : OracleWalshInitializedRange r keys count)
    (hPayloadLive : OracleWalshInitializedRange r payload count)
    (hMaskPowersLive : OracleWalshInitializedRange r maskPowers levels) :
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable shiftL shiftR routeFr decodePowers bits right
    (∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame args i) →
    Exec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t →
    (∀ after work ready,
      walshGlobalGood good normal → r ⊆ ready →
      Exec lim P (d+2) (walshLocatorPhysicalLookupBody C.pPack C.pRead) ⟨frame args,μ⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+2) (walshLocatorPhysicalLookupBody C.pPack C.pRead)
        ⟨frame args,μ⟩ after work ready final) →
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t r final := by
  intro args hLoad hRun hLookup
  have hMaskPtr : μ (ctx+2) = (maskCtx : ℤ) := by
    simpa only [show frame args 2 = (maskCtx : ℤ) by rfl] using
      hLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hKey := (walshPrivateMaskKey_meets (d := d+3) (μ := μ)
    normal C.hMaskKey hN hNormalFit hSpace hFour hCap).mono le_rfl (fun _ _ hp => hp.2)
  have hMask := walshPhysicalMaskCatalog_meets (d := d+2) normal good C.hMaskCode C.hMaskKey C.hMaskFind
    C.hMaskSearch C.hMaskStep hDepth hN hNormalFit hMaskFit hSpace hFour hCap
    (by simpa using hMaskFields.get (i := 0) (by change 0 < 5; decide))
    (hMaskFields.get (i := 1) (by change 1 < 5; decide)) (hMaskFields.get (i := 2) (by change 2 < 5; decide))
    (hMaskFields.get (i := 3) (by change 3 < 5; decide)) (hMaskFields.get (i := 4) (by change 4 < 5; decide))
    hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow hKeysFit hPayFit hSound hComplete
  exact oracleLightWalshWeightedRequest_fromConcretePhysical_initialized right good normal C.hCount C.hGuard
    C.hContextRead C.hLookupEntry C.hMaskCode C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep hKey hMask
    (by omega) (by omega) hSpace (by omega) hLoad hMaskPtr hMaskFields hNormalLive hOppositeLive hWeightLive
    hReaderContextLive hMaskContextLive hKeysLive hPayloadLive hMaskPowersLive (by
      intro i hi hl
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      rw [← Nat.cast_add,Int.toNat_natCast,hPow n (by exact_mod_cast hl)]
      positivity) hRun hLookup

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowConcreteOperand_initialized
    {lim : Limits} {P : Program}
    {d t entry normalPtr oppositePtr M k weightPowers ctx maskCtx levels count keys maskPowers payload
      gamma xi band route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable routeFr decodePowers bits V base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (C : SelectorLowConcreteOperandCode P entry)
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hMaskFit : maskCtx+5 ≤ lim.space)
    (hCtxFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : (4 : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hMono : ∀ a b, a ≤ b → b < count → μ (keys+a) ≤ μ (keys+b))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space) (hPowers : maskPowers+levels ≤ lim.space)
    (hPow : ∀ a < levels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hKeysFit : ∀ a < count, |μ (keys+a)| ≤ lim.word)
    (hPayFit : ∀ a < count, |μ (payload+a)| ≤ lim.word)
    (hSound : ∀ a < count, ∃ Q : ↥good, μ (keys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ a < count, μ (keys+a) = selectorFiniteMaskKey Q.val.val)
    (hNormalLive : OracleWalshInitializedRange r normalPtr (M+k : ℕ))
    (hOppositeLive : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hWeightLive : OracleWalshInitializedRange r weightPowers (M+k+1 : ℕ))
    (hReaderContextLive : OracleWalshInitializedRange r ctx 43)
    (hMaskContextLive : OracleWalshInitializedRange r maskCtx 5)
    (hKeysLive : OracleWalshInitializedRange r keys count)
    (hPayloadLive : OracleWalshInitializedRange r payload count)
    (hMaskPowersLive : OracleWalshInitializedRange r maskPowers levels)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (xorPowers+j))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hKFit : (k : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (xorPowers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : xorPowers+M ≤ lim.space)
    (hXorPowersLive : OracleWalshInitializedRange r xorPowers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length)
    (hFieldFit : ∀ z ∈ walshPhysicalRouteDescriptorWords M (2^M)
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
      xorPowers leftTable rightTable i.val j.val lookupCtx, |z| ≤ lim.word)
    (hAccepted : ∀ (hcPrivate : (alignedNormalPrivate normal).card = M)
      (hGood : (⟨alignedNormalPrivate normal,hcPrivate⟩ : WalshBandBlock M k) ∈ good),
      let suffix := walshAcceptedNormalSuffix good normal hcPrivate hGood (walshRawAddress Ξ opposite 1)
      let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
      let mi := (selectorPhysicalGoodRank good suffix.1).val
      let nr := (walshWordIndex k suffix.2.1).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word ∧
        (∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mi,nr,4^k,2^k,
          selectorPhysicalBandWidth good] : List ℕ), (z : ℤ) ≤ lim.word) ∧
        ((mi*4^k+nr*2^k : ℕ) : ℤ) ≤ lim.word) :
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame args i) →
    Exec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t r final := by
  intro args hLoad hRun
  refine oracleLightSelectorLowConcreteOperand_fromReaderTables_initialized right C good normal
    (by omega) hN hNormalFit hMaskFit hCtxFit hSpace hFour hCap hMaskFields hMono hLevels hLevelFit hFit
    hKeys hPay hPowers hPow hKeysFit hPayFit hSound hComplete hNormalLive hOppositeLive hWeightLive
    hReaderContextLive hMaskContextLive hKeysLive hPayloadLive hMaskPowersLive hLoad hRun ?_
  intro after work ready hGood hKeep hLookupRun
  obtain ⟨hc,hg⟩ := hGood
  obtain ⟨hRankBound,hRankBits,hRankFit,hArgFit,hSliceFit⟩ := hAccepted hc hg
  have hC0 : μ maskCtx = (levels : ℤ) := by simpa using hMaskFields.get (i := 0) (by change 0 < 5; decide)
  have hC1 : μ (maskCtx+1) = (count : ℤ) := hMaskFields.get (i := 1) (by change 1 < 5; decide)
  have hC2 : μ (maskCtx+2) = (keys : ℤ) := hMaskFields.get (i := 2) (by change 2 < 5; decide)
  have hC3 : μ (maskCtx+3) = (maskPowers : ℤ) := hMaskFields.get (i := 3) (by change 3 < 5; decide)
  have hC4 : μ (maskCtx+4) = (payload : ℤ) := hMaskFields.get (i := 4) (by change 4 < 5; decide)
  obtain ⟨hPackSpec,hPackTrack⟩ := oracleLightWalshAcceptedPack_fromCatalog_spec_initialized (d := d+3)
    normal good hc hg Ξ opposite C.hPack C.hNormalCode C.hFrequencyCode C.hFrequencyRow C.hMaskCode
    C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep (by omega) hN hNormalFit hMaskFit hSpace hFour
    hCap hC0 hC1 hC2 hC3 hC4 hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow hKeysFit hPayFit
    hSound hComplete hO hΞ hOppositeFit hXiFit hOuter hKFit hWidthFit
    (hNormalLive.mono hKeep) (hOppositeLive.mono hKeep) (hXi.mono hKeep) (hMaskContextLive.mono hKeep)
    (hKeysLive.mono hKeep) (hPayloadLive.mono hKeep) (hMaskPowersLive.mono hKeep) hRankFit
  exact oracleLightWalshLocatorPhysicalLookup_concreteQuery_initialized (d := d+2) right good Γ Ξ normal opposite
    shiftsL shiftsR i j keep hc hg C.hPack C.hRead C.hDecode C.hDiv C.hMod C.hQuot C.hRelay
    C.hDescriptor C.hWrite C.hPrepared C.hPrepare C.hLookupCode (by omega) C.hRank C.hRow C.hContext
    C.hRouteCode C.hx C.hg C.hSink (by omega) hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hXorPowersLive.mono hKeep) (hLeft.mono hKeep) (hRight.mono hKeep) (hNormalLive.mono hKeep)
    (hOppositeLive.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) hWidth hLabels
    hRankBound hRankBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep hShiftLRegion hShiftRRegion
    hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart
    hKeepDecode hKeepAlloc hKeepLookup hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit
    (hDecodeLive.mono hKeep) (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep)
    hPackSpec hPackTrack hFieldFit hLookupRun

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowSourceGatedOperand_initialized
    {lim : Limits} {P : Program}
    {d t entry normalPtr oppositePtr M k weightPowers ctx maskCtx levels count keys maskPowers payload
      gamma xi band route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftBase rightBase routeFr decodePowers bits V base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (C : SelectorLowConcreteOperandCode P entry true)
    (good : Finset (WalshBandBlock M k)) (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hDepth : d+10 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hMaskFit : maskCtx+5 ≤ lim.space)
    (hCtxFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : (4 : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hMono : ∀ a b, a ≤ b → b < count → μ (keys+a) ≤ μ (keys+b))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space) (hPowers : maskPowers+levels ≤ lim.space)
    (hPow : ∀ a < levels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hKeysFit : ∀ a < count, |μ (keys+a)| ≤ lim.word)
    (hPayFit : ∀ a < count, |μ (payload+a)| ≤ lim.word)
    (hSound : ∀ a < count, ∃ Q : ↥good, μ (keys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ a < count, μ (keys+a) = selectorFiniteMaskKey Q.val.val)
    (hNormalLive : OracleWalshInitializedRange r normalPtr (M+k : ℕ))
    (hOppositeLive : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hWeightLive : OracleWalshInitializedRange r weightPowers (M+k+1 : ℕ))
    (hReaderContextLive : OracleWalshInitializedRange r ctx 43)
    (hMaskContextLive : OracleWalshInitializedRange r maskCtx 5)
    (hKeysLive : OracleWalshInitializedRange r keys count)
    (hPayloadLive : OracleWalshInitializedRange r payload count)
    (hMaskPowersLive : OracleWalshInitializedRange r maskPowers levels)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (xorPowers+j))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hKFit : (k : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (xorPowers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : xorPowers+M ≤ lim.space)
    (hXorPowersLive : OracleWalshInitializedRange r xorPowers M)
    (hLeft : OracleWalshInitializedRange r leftBase
      ((if right then 2^M else good.card*2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightBase
      ((if right then good.card*2^M else 2^M : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length)
    (hFieldFit : ∀ mask < good.card, ∀ z ∈ walshPhysicalRouteDescriptorWords M (2^M)
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
      xorPowers (if right then leftBase else leftBase+mask*2^M)
        (if right then rightBase+mask*2^M else rightBase) i.val j.val lookupCtx, |z| ≤ lim.word)
    (hAccepted : ∀ (hcPrivate : (alignedNormalPrivate normal).card = M)
      (hGood : (⟨alignedNormalPrivate normal,hcPrivate⟩ : WalshBandBlock M k) ∈ good),
      let suffix := walshAcceptedNormalSuffix good normal hcPrivate hGood (walshRawAddress Ξ opposite 1)
      let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSortedSuffixRank good suffix).val
      let mi := (selectorPhysicalGoodRank good suffix.1).val
      let nr := (walshWordIndex k suffix.2.1).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word ∧
        (∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mi,nr,4^k,2^k,
          selectorPhysicalBandWidth good] : List ℕ), (z : ℤ) ≤ lim.word) ∧
        ((mi*4^k+nr*2^k : ℕ) : ℤ) ≤ lim.word) :
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftBase rightBase i.val j.val routeFr decodePowers bits right
    (∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame args i) →
    Exec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t r final := by
  intro args hLoad hRun
  refine oracleLightSelectorLowConcreteOperand_fromReaderTables_initialized right C good normal
    (by omega) hN hNormalFit hMaskFit hCtxFit hSpace hFour hCap hMaskFields hMono hLevels hLevelFit hFit
    hKeys hPay hPowers hPow hKeysFit hPayFit hSound hComplete hNormalLive hOppositeLive hWeightLive
    hReaderContextLive hMaskContextLive hKeysLive hPayloadLive hMaskPowersLive hLoad hRun ?_
  intro after work ready hGood hKeep hLookupRun
  obtain ⟨hc,hg⟩ := hGood
  obtain ⟨hRankBound,hRankBits,hRankFit,hArgFit,hSliceFit⟩ := hAccepted hc hg
  have hC0 : μ maskCtx = (levels : ℤ) := by simpa using hMaskFields.get (i := 0) (by change 0 < 5; decide)
  have hC1 : μ (maskCtx+1) = (count : ℤ) := hMaskFields.get (i := 1) (by change 1 < 5; decide)
  have hC2 : μ (maskCtx+2) = (keys : ℤ) := hMaskFields.get (i := 2) (by change 2 < 5; decide)
  have hC3 : μ (maskCtx+3) = (maskPowers : ℤ) := hMaskFields.get (i := 3) (by change 3 < 5; decide)
  have hC4 : μ (maskCtx+4) = (payload : ℤ) := hMaskFields.get (i := 4) (by change 4 < 5; decide)
  obtain ⟨hPackSpec,hPackTrack⟩ := oracleLightWalshAcceptedPack_fromCatalog_spec_initialized (d := d+3)
    normal good hc hg Ξ opposite C.hPack C.hNormalCode C.hFrequencyCode C.hFrequencyRow C.hMaskCode
    C.hMaskKey C.hMaskFind C.hMaskSearch C.hMaskStep (by omega) hN hNormalFit hMaskFit hSpace hFour
    hCap hC0 hC1 hC2 hC3 hC4 hMono hLevels hLevelFit hFit hKeys hPay hPowers hPow hKeysFit hPayFit
    hSound hComplete hO hΞ hOppositeFit hXiFit hOuter hKFit hWidthFit
    (hNormalLive.mono hKeep) (hOppositeLive.mono hKeep) (hXi.mono hKeep) (hMaskContextLive.mono hKeep)
    (hKeysLive.mono hKeep) (hPayloadLive.mono hKeep) (hMaskPowersLive.mono hKeep) hRankFit
  let suffix := walshAcceptedNormalSuffix good normal hc hg (walshRawAddress Ξ opposite 1)
  let mask := (selectorPhysicalGoodRank good suffix.1).val
  have hMaskRank : mask < good.card := (selectorPhysicalGoodRank good suffix.1).isLt
  have hRow (base : ℕ) (live : OracleWalshInitializedRange r base ((good.card*2^M : ℕ) : ℤ)) :
      OracleWalshInitializedRange r ((base+mask*2^M : ℕ) : ℤ) ((2^M : ℕ) : ℤ) := by
    intro off hOff hFit
    have hNext := Nat.mul_le_mul_right (2^M : ℕ) (Nat.succ_le_of_lt hMaskRank)
    rw [Nat.succ_mul] at hNext
    have hNextZ : ((mask*2^M+2^M : ℕ) : ℤ) ≤ ((good.card*2^M : ℕ) : ℤ) := by exact_mod_cast hNext
    have hWord := live (((mask*2^M : ℕ) : ℤ)+off) (by positivity) (by push_cast at hFit hNextZ ⊢; omega)
    simpa only [Nat.cast_add,add_assoc] using hWord
  have hLeftRow : OracleWalshInitializedRange r
      ((if right then leftBase else leftBase+mask*2^M : ℕ) : ℤ) ((2^M : ℕ) : ℤ) := by
    cases right
    · exact hRow _ hLeft
    · exact hLeft
  have hRightRow : OracleWalshInitializedRange r
      ((if right then rightBase+mask*2^M else rightBase : ℕ) : ℤ) ((2^M : ℕ) : ℤ) := by
    cases right
    · exact hRight
    · exact hRow _ hRight
  exact oracleLightWalshLocatorSourceRoute_concreteQuery_initialized (d := d+2) right good Γ Ξ normal opposite
    shiftsL shiftsR i j keep hc hg C.hPack C.hRead.1 C.hDecode C.hDiv C.hMod C.hQuot C.hRead.2 C.hRelay
    C.hDescriptor C.hWrite C.hPrepared C.hPrepare C.hLookupCode (by omega) C.hRank C.hRow C.hContext
    C.hRouteCode C.hx C.hg C.hSink (by omega) hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hXorPowersLive.mono hKeep) (hLeftRow.mono hKeep) (hRightRow.mono hKeep) (hNormalLive.mono hKeep)
    (hOppositeLive.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) hWidth hLabels
    hRankBound hRankBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep hShiftLRegion hShiftRRegion
    hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart
    hKeepDecode hKeepAlloc hKeepLookup hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit
    (hDecodeLive.mono hKeep) (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep)
    hPackSpec hPackTrack (hFieldFit mask hMaskRank) hLookupRun

set_option maxHeartbeats 2500000 in
theorem oracleLightSelectorLowNativeOperand_initialized
    {lim : Limits} {P : Program}
    {d t entry normalPtr oppositePtr M k weightPowers ctx maskCtx
      gamma xi band route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable routeFr decodePowers bits V base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (C : SelectorLowNativeOperandCode P entry)
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card) (phase : ↥good) (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hDepth : d+9 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hNormalFit : normalPtr+(M+k) ≤ lim.space) (hMaskFit : maskCtx+2 ≤ lim.space)
    (hCtxFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : (4 : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPhase : Seg μ maskCtx (walshFixedPhaseMaskFields order phase))
    (hPhaseKeyWord : |selectorFiniteMaskKey phase.val.val| ≤ lim.word)
    (hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word)
    (hPhaseRankWord : ((order phase).val : ℤ)+1 ≤ lim.word)
    (hNormalLive : OracleWalshInitializedRange r normalPtr (M+k : ℕ))
    (hOppositeLive : OracleWalshInitializedRange r oppositePtr (M+k : ℕ))
    (hWeightLive : OracleWalshInitializedRange r weightPowers (M+k+1 : ℕ))
    (hReaderContextLive : OracleWalshInitializedRange r ctx 43)
    (hMaskContextLive : OracleWalshInitializedRange r maskCtx 2)
    (hNormalKeep : ∀ j < M+k, keep (normalPtr+j))
    (hOppositeKeep : ∀ j < M+k, keep (oppositePtr+j))
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (xorPowers+j))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hOppositeFit : oppositePtr+(M+k) ≤ lim.space)
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hKFit : (k : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (xorPowers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : xorPowers+M ≤ lim.space)
    (hXorPowersLive : OracleWalshInitializedRange r xorPowers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length)
    (hFieldFit : ∀ z ∈ walshPhysicalRouteDescriptorWords M (2^M)
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
      xorPowers leftTable rightTable i.val j.val lookupCtx, |z| ≤ lim.word)
    (hAccepted : ∀ (hcPrivate : (alignedNormalPrivate normal).card = M)
      (hGood : (⟨alignedNormalPrivate normal,hcPrivate⟩ : WalshBandBlock M k) ∈ good),
      (⟨alignedNormalPrivate normal,hcPrivate⟩ : WalshBandBlock M k) = phase.val →
      let suffix := walshAcceptedNormalSuffix good normal hcPrivate hGood (walshRawAddress Ξ opposite 1)
      let rank := band*selectorPhysicalBandWidth good+(selectorPhysicalSuffixRankOf order suffix).val
      let mi := (order suffix.1).val
      let nr := (walshWordIndex k suffix.2.1).val
      rank ≤ V ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word ∧
        (∀ z ∈ ([arena,side,blocks,block,bands,band,stride,mi,nr,4^k,2^k,
          selectorPhysicalBandWidth good] : List ℕ), (z : ℤ) ≤ lim.word) ∧
        ((mi*4^k+nr*2^k : ℕ) : ℤ) ≤ lim.word) :
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame args i) →
    Exec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      ⟨frame [normalPtr,oppositePtr,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,ctx],μ⟩ out t r final := by
  intro args hLoad hRun
  let phaseKey := selectorFiniteMaskKey phase.val.val
  have hMaskPtr : μ (ctx+2) = (maskCtx : ℤ) := by
    simpa only [show frame args 2 = (maskCtx : ℤ) by rfl] using
      hLoad 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFields := walshFixedPhaseMaskFields_get order phase hPhase
  have hMatch : selectorFiniteMaskKey (alignedNormalPrivate normal) = phaseKey ↔
      walshGlobalGood {phase.val} normal :=
    walshFixedPhaseMask_mem_iff (good := {phase.val})
      ⟨phase.val,Finset.mem_singleton_self _⟩ normal (fun hc hg =>
        Subtype.ext (Finset.mem_singleton.mp hg))
  have hKey := (walshPrivateMaskKey_meets (d := d+3) (μ := μ)
    normal C.hMaskKey hN hNormalFit hSpace hFour hCap).mono le_rfl (fun _ _ hp => hp.2)
  have hMask := walshFixedPhaseMaskRank_meets (d := d+2) normal phaseKey C.hMaskCode C.hMaskKey
    (by omega) hN hNormalFit hMaskFit hSpace hFour hCap hFields.1 hFields.2
    hPhaseKeyWord hKeyWord hPhaseRankWord
  refine oracleLightWalshWeightedRequest_fixedPhase_initialized right {phase.val} normal
    C.hCount C.hGuard C.hContextRead C.hLookupEntry C.hMaskCode C.hMaskKey hKey
    (hMask.mono le_rfl (fun _ _ h => by
      refine ⟨h.2, ?_⟩
      rw [h.1, ← hMatch]
      split <;> simp_all <;> omega))
    (by omega) (by omega) hSpace (by omega) hLoad hMaskPtr hNormalLive hOppositeLive hWeightLive
    hReaderContextLive hMaskContextLive hRun ?_
  intro after work ready hGood hKeep hLookupRun
  obtain ⟨hc,hg⟩ := hGood
  have hBlock := Finset.mem_singleton.mp hg
  have hCatalog : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good :=
    hBlock.symm ▸ phase.property
  have hPhaseEq : (⟨⟨alignedNormalPrivate normal,hc⟩,hCatalog⟩ : ↥good) = phase :=
    Subtype.ext hBlock
  obtain ⟨hRankBound,hRankBits,hRankFit,hArgFit,hSliceFit⟩ := hAccepted hc hCatalog hBlock
  obtain ⟨hPackSpec,hPackTrack⟩ := oracleLightWalshAcceptedPack_fixedPhase_spec_initialized (d := d+3)
    normal good order hc hCatalog Ξ opposite C.hPack C.hNormalCode C.hFrequencyCode C.hFrequencyRow
    C.hMaskCode C.hMaskKey (by omega) hN hNormalFit hMaskFit hSpace hFour hCap
    (by rwa [hPhaseEq]) hKeyWord (by rwa [hPhaseEq])
    hO hΞ hOppositeFit hXiFit hOuter hKFit hWidthFit
    (hNormalLive.mono hKeep) (hOppositeLive.mono hKeep) (hXi.mono hKeep)
    (hMaskContextLive.mono hKeep) hRankFit
  exact oracleLightWalshLocatorPhysicalLookup_concreteQueryOf_initialized (d := d+2) right good order Γ Ξ normal opposite
    shiftsL shiftsR i j keep hc hCatalog C.hPack C.hRead C.hDecode C.hDiv C.hMod C.hQuot C.hRelay
    C.hDescriptor C.hWrite C.hPrepared C.hPrepare C.hLookupCode (by omega) C.hRank C.hRow C.hContext
    C.hRouteCode C.hx C.hg C.hSink (by omega) hNormalKeep hOppositeKeep hGammaKeep hXiKeep hPowerKeep
    hN hO hΓ hΞ hNormalFit hOppositeFit hGammaFit hXiFit hSpace hFour hInner hOuter hPowerVals hPowerFit
    (hXorPowersLive.mono hKeep) (hLeft.mono hKeep) (hRight.mono hKeep) (hNormalLive.mono hKeep)
    (hOppositeLive.mono hKeep) (hGamma.mono hKeep) (hXi.mono hKeep) (hBandLive.mono hKeep) hWidth hLabels
    hRankBound hRankBits hMaxW hMaxL hDecodePow hDecodeRegion hRouteFit hDecodeSep hShiftLRegion hShiftRRegion
    hShiftL hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart
    hKeepDecode hKeepAlloc hKeepLookup hBase hArgFit hGroupFit hBlocksFit hBaseFit hSliceFit
    (hDecodeLive.mono hKeep) (hShiftLLive.mono hKeep) (hShiftRLive.mono hKeep)
    hPackSpec hPackTrack hFieldFit hLookupRun

set_option maxHeartbeats 3500000 in
theorem oracleLightSelectorLowConcreteCartesianOperand_initialized {lim : Limits} {P : Program}
    {d t entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx maskCount maskKeys maskPowers
      maskPayload capL capR readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {out : State} {live : Set ℤ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowConcreteOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+10 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readLeft : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (readRight : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoaded mem base good table)
    (readValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+5 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readMask0 : mem maskCtx = (maskLevels : ℤ))
    (readMask1 : mem (maskCtx+1) = (maskCount : ℤ))
    (readMask2 : mem (maskCtx+2) = (maskKeys : ℤ))
    (readMask3 : mem (maskCtx+3) = (maskPowers : ℤ))
    (readMask4 : mem (maskCtx+4) = (maskPayload : ℤ))
    (readMaskMono : ∀ a b, a ≤ b → b < maskCount → mem (maskKeys+a) ≤ mem (maskKeys+b))
    (readMaskLevels : maskCount < 2^maskLevels)
    (readMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (readMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (readMaskKeys : maskKeys+maskCount ≤ lim.space)
    (readMaskPay : maskPayload+maskCount ≤ lim.space)
    (readMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (readMaskPow : ∀ a < maskLevels, mem (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (readMaskKeysFit : ∀ a < maskCount, |mem (maskKeys+a)| ≤ lim.word)
    (readMaskPayFit : ∀ a < maskCount, |mem (maskPayload+a)| ≤ lim.word)
    (readMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      mem (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (readMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → p+n ≤ fr)
    (hPowersLive : OracleWalshInitializedRange live powers bits)
    (hScatterLive : OracleWalshInitializedRange live scatterCtx 6)
    (hLocNLive : OracleWalshInitializedRange live locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange live locO (M+k : ℕ))
    (hReaderLive : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → OracleWalshInitializedRange live p n)
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get translationL) (shiftsR.get translationR))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR translationL translationR capL capR)
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftTable rightTable translationL.val translationR.val routeFr decodePowers bits right
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →

    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t live final ∧
      t ≤ selectorLowCartesianOperandTime M k a rankBits bits maskLevels ∧
      out.loc 0 = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out.mem fr := by
  intro w normal opposite frequency masked args hLoad hRanks hOutput
  refine oracleLightSelectorLowAlignedCartesianPhysicalOperand_initialized 0 i o QN QO right run good Γ Ξ masked
    readerCode he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail
    hPowersLive hScatterLive hLocNLive hLocOLive h ?_ ?_
  · intro mid hN hO hPreserved
    refine selectorLowConcreteOperand_of_frame_meets (μ := mem) (mem := mid)
      right run good table Γ Ξ normal opposite QL QR shiftsL shiftsR translationL translationR
      capL capR readerCode (by omega) hN hO
      readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
      readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readLeft readRight
      readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
      readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
      readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
      readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readMaskCtx readMaskCap readMask0 readMask1
      readMask2 readMask3 readMask4 readMaskMono readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay
      readMaskPowers readMaskPow readMaskKeysFit readMaskPayFit readMaskSound readMaskComplete readContextFit readLarge readWeightPow
      readWeightRegion readFr readRun readWeight
      (selectorWalshPhysicalContextFrame_of_seg rfl hLoad) hRanks hOutput ?_
    intro p n hRegion off hOff
    exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


  · intro produced after work ready hLive hNLive hOLive hN hO hPreserved hRun
    have hKept {p n : ℕ} (hp : (p,n) ∈ selectorLowConcreteOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
        maskPowers maskLevels readerCtx weightPowers M k) {off : ℕ} (ho : off < n) :
        produced.mem (p+off) = mem (p+off) :=
      hPreserved _ (by have := hReadPrefixFits p n hp; omega)
    have hLiveRegion {p n : ℕ} (hp : (p,n) ∈ selectorLowConcreteOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
        maskPowers maskLevels readerCtx weightPowers M k) : OracleWalshInitializedRange ready p n :=
      (hReaderLive p n hp).mono hLive
    let keep := fun z => z < min route (min lookupCtx routeCtx)
    obtain ⟨hBeforeN,hBeforeO,hBeforeΓ,hBeforeΞ,hBeforeP,_,_,hBeforeShiftL,hBeforeShiftR,_⟩ := readBeforeRoute
    obtain ⟨hWithinN,hWithinO,hWithinΓ,hWithinΞ,hWithinP,_,_⟩ := readReadPrefix
    have hKeep {p n : ℕ} (hb : p+n ≤ route) (hc : p+n ≤ min lookupCtx routeCtx) {j : ℕ}
        (hj : j < n) : keep (p+j) := by dsimp [keep]; omega
    have hΓ (a : Fin M) (b : Fin (M+k)) :
        produced.mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < M*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := gamma) (n := M*(M+k)) (by simp [selectorLowConcreteOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΓ a b
    have hΞ (a : Fin k) (b : Fin (M+k)) :
        produced.mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < k*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := xi) (n := k*(M+k)) (by simp [selectorLowConcreteOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΞ a b
    have hMaskFields : Seg produced.mem maskCtx [maskLevels,maskCount,maskKeys,maskPowers,maskPayload] := by
      intro z hz
      have hz' : z < 5 := hz
      rw [hKept (p := maskCtx) (n := 5) (by simp [selectorLowConcreteOperandReadRegions]) hz']
      interval_cases z <;> first | simpa using readMask0 | exact readMask1 | exact readMask2 | exact readMask3 | exact readMask4
    have hLoad' : Seg produced.mem readerCtx args := by
      intro z hz
      have hz' : z < 43 := hz
      exact (hKept (p := readerCtx) (n := 43) (by simp [selectorLowConcreteOperandReadRegions]) hz').trans (hLoad z hz)
    have hKeys' (z : ℕ) (hz : z < maskCount) : produced.mem (maskKeys+z) = mem (maskKeys+z) :=
      hKept (p := maskKeys) (n := maskCount) (by simp [selectorLowConcreteOperandReadRegions]) hz
    have hPayload' (z : ℕ) (hz : z < maskCount) : produced.mem (maskPayload+z) = mem (maskPayload+z) :=
      hKept (p := maskPayload) (n := maskCount) (by simp [selectorLowConcreteOperandReadRegions]) hz
    have hInner : ((2^M : ℕ) : ℤ) ≤ lim.word := by
      have hNat : 2^M ≤ (2^M)*(2^M) := Nat.le_mul_of_pos_right _ (by positivity)
      exact (Nat.cast_le.mpr hNat).trans readInnerPow
    have hWidthFit := readArgBounds (selectorPhysicalBandWidth good) (by simp)
    have hKFit := readLookupArgs k (by simp)
    refine oracleLightSelectorLowConcreteOperand_initialized right readerCode good normal opposite Γ Ξ
      shiftsL shiftsR translationL translationR keep (by omega) hN readNormal readMaskCtx readContextFit
      readSpace readFour readMaskCap hMaskFields
      (fun a b hab hb => by rw [hKeys' a (by omega),hKeys' b hb]; exact readMaskMono a b hab hb)
      readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay readMaskPowers
      (fun a ha => (hKept (p := maskPowers) (n := maskLevels) (by simp [selectorLowConcreteOperandReadRegions]) ha).trans
        (readMaskPow a ha))
      (fun a ha => by rw [hKeys' a ha]; exact readMaskKeysFit a ha)
      (fun a ha => by rw [hPayload' a ha]; exact readMaskPayFit a ha)
      (fun a ha => by rw [hKeys' a ha,hPayload' a ha]; exact readMaskSound a ha)
      (fun Q => let ⟨a,ha,heq⟩ := readMaskComplete Q; ⟨a,ha,(hKeys' a ha).trans heq⟩)
      hNLive hOLive
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (fun j hj => hKeep hBeforeN hWithinN hj) (fun j hj => hKeep hBeforeO hWithinO hj)
      (fun j hj => hKeep hBeforeΓ hWithinΓ hj) (fun j hj => hKeep hBeforeΞ hWithinΞ hj)
      (fun j hj => hKeep hBeforeP hWithinP hj)
      hO hΓ hΞ readOpp readGamma readXi hInner readOuterPow hKFit
      (fun z hz => (hKept (p := readerPowers) (n := M) (by simp [selectorLowConcreteOperandReadRegions]) hz).trans
        (readPowers z hz))
      readPowersRegion (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      readDecodeWidth readDecodeLabels hWidthFit readMaxW readMaxL
      (readDecodePow.congr (fun z hz => hKept (p := decodePowers) (n := bits)
        (by simp [selectorLowConcreteOperandReadRegions]) (by simpa only [length_powList] using hz)))
      readDecodeRegion readDecodeFr readDecodeSep readShiftLRegion readShiftRRegion
      (fun a => (hKept (p := shiftTableL) (n := shiftsL.length) (by simp [selectorLowConcreteOperandReadRegions])
        a.isLt).trans (readShiftL a))
      (fun a => (hKept (p := shiftTableR) (n := shiftsR.length) (by simp [selectorLowConcreteOperandReadRegions])
        a.isLt).trans (readShiftR a))
      hBeforeShiftL hBeforeShiftR readRouteRegion readLookup readRouteDataSep readRouteSep
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      readBandBase readGroup readBlocks (by omega)
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions])) ?_ ?_ (selectorWalshPhysicalContextFrame_of_seg rfl hLoad') hRun
    · intro z hz
      have hShiftLFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get translationL r))).isLt
      have hShiftRFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get translationR r))).isLt
      have hLF := translationL.isLt
      have hRF := translationR.isLt
      simp only [walshPhysicalRouteDescriptorWords,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals rw [abs_of_nonneg (by positivity)]
      all_goals first | exact hInner | omega
    · intro hc hg
      dsimp only
      let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
      obtain ⟨hBound,hBits,hFit⟩ := hRanks hc hg
      have hCard : good.card ≤ selectorPhysicalBandWidth good := by
        unfold selectorPhysicalBandWidth
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have hMaskFits : ((selectorPhysicalGoodRank good suffix.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr ((selectorPhysicalGoodRank good suffix.1).isLt.le.trans hCard)).trans hWidthFit
      have hNormalFits : ((walshWordIndex k suffix.2.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr (walshWordIndex k suffix.2.1).isLt.le).trans readOuterPow
      have hSlice := walshPhysicalNativeSlice_lt good suffix.1 suffix.2.1
      refine ⟨hBound,hBits,hFit,?_,(Nat.cast_le.mpr hSlice.le).trans hWidthFit⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hMaskFits | exact hNormalFits | exact readArgBounds _ (by simp)

set_option maxHeartbeats 3500000 in
theorem oracleLightSelectorLowSourceGatedCartesianOperand_initialized {lim : Limits} {P : Program}
    {d t entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx maskCount maskKeys maskPowers
      maskPayload readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {out : State} {live : Set ℤ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    {Region : Type*} (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowConcreteOperandCode P pRead true)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+11 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readUnusedL : right = true → shiftsL.Nodup)
    (readUnusedR : right = false → shiftsR.Nodup)
    (readLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (readRightSize : rightBase+good.card*2^M ≤ lim.space)
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoaded mem base good (walshTransformBand table))
    (readValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+5 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readMask0 : mem maskCtx = (maskLevels : ℤ))
    (readMask1 : mem (maskCtx+1) = (maskCount : ℤ))
    (readMask2 : mem (maskCtx+2) = (maskKeys : ℤ))
    (readMask3 : mem (maskCtx+3) = (maskPowers : ℤ))
    (readMask4 : mem (maskCtx+4) = (maskPayload : ℤ))
    (readMaskMono : ∀ a b, a ≤ b → b < maskCount → mem (maskKeys+a) ≤ mem (maskKeys+b))
    (readMaskLevels : maskCount < 2^maskLevels)
    (readMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (readMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (readMaskKeys : maskKeys+maskCount ≤ lim.space)
    (readMaskPay : maskPayload+maskCount ≤ lim.space)
    (readMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (readMaskPow : ∀ a < maskLevels, mem (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (readMaskKeysFit : ∀ a < maskCount, |mem (maskKeys+a)| ≤ lim.word)
    (readMaskPayFit : ∀ a < maskCount, |mem (maskPayload+a)| ≤ lim.word)
    (readMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      mem (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (readMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → p+n ≤ fr)
    (hPowersLive : OracleWalshInitializedRange live powers bits)
    (hScatterLive : OracleWalshInitializedRange live scatterCtx 6)
    (hLocNLive : OracleWalshInitializedRange live locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange live locO (M+k : ℕ))
    (hReaderLive : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → OracleWalshInitializedRange live p n)
    (hCatalogL : OracleWalshInitializedRange live leftBase
      ((if right then 2^M else good.card*2^M : ℕ) : ℤ))
    (hCatalogR : OracleWalshInitializedRange live rightBase
      ((if right then good.card*2^M else 2^M : ℕ) : ℤ))
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshRegionalSourceGatedBand right table Γ shiftsL shiftsR translationL translationR regions sites cap
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftBase rightBase translationL.val translationR.val routeFr decodePowers bits right
    (if right then WalshPhysicalAxisOrdinalCatalogLoaded mem rightBase good shiftsR
      (fun Q q shift => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) shift)
    else WalshPhysicalAxisOrdinalCatalogLoaded mem leftBase good shiftsL
      (fun Q q shift => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) shift)) →
    (∀ q : Fin M → Bool,
      mem ((if right then leftBase else rightBase)+(walshWordIndex M q).val) =
        if right then (translationL.val : ℤ) else (translationR.val : ℤ)) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      leftTable = if right then leftBase else leftBase+
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val*2^M) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      rightTable = if right then rightBase+
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val*2^M else rightBase) →
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →

    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t live final ∧
      t ≤ selectorLowCartesianOperandTime M k a rankBits bits maskLevels+80 ∧
      out.loc 0 = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out.mem fr := by
  intro w normal opposite frequency masked args hLoadedCatalog hInactive readLeftSelect readRightSelect hLoad hRanks hOutput
  have readLeft : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q,
      mem (leftTable+(walshWordIndex M q).val) =
        if right then (translationL.val : ℤ) else (walshTranslationOrdinal shiftsL
          (fun q shift => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
            regions sites cap (walshVectorEquiv M q) shift) q : ℤ) := by
    intro hc hg q
    rw [readLeftSelect hc hg]
    cases right
    · exact hLoadedCatalog ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ q
    · exact hInactive q
  have readRight : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q,
      mem (rightTable+(walshWordIndex M q).val) =
        if right then (walshTranslationOrdinal shiftsR
          (fun q shift => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
            regions sites cap (walshVectorEquiv M q) shift) q : ℤ) else (translationR.val : ℤ) := by
    intro hc hg q
    rw [readRightSelect hc hg]
    cases right
    · exact hInactive q
    · exact hLoadedCatalog ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ q
  refine oracleLightSelectorLowAlignedCartesianPhysicalOperand_initialized 80 i o QN QO right run good Γ Ξ masked
    readerCode he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail
    hPowersLive hScatterLive hLocNLive hLocOLive h ?_ ?_
  · intro mid hN hO hPreserved
    refine selectorLowConcreteOperand_sourceGated_of_frame_meets (μ := mem) (mem := mid)
      right run good table Γ Ξ normal opposite shiftsL shiftsR translationL translationR
      regions sites cap readerCode (by omega) hN hO
      readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
      readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readUnusedL readUnusedR readLeft readRight
      readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
      readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
      readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
      readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readLeftSelect readRightSelect readLeftSize readRightSize readMaskCtx readMaskCap readMask0 readMask1
      readMask2 readMask3 readMask4 readMaskMono readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay
      readMaskPowers readMaskPow readMaskKeysFit readMaskPayFit readMaskSound readMaskComplete readContextFit readLarge readWeightPow
      readWeightRegion readFr readRun readWeight
      hLoad hRanks hOutput ?_
    intro p n hRegion off hOff
    exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


  · intro produced after work ready hLive hNLive hOLive hN hO hPreserved hRun
    have hKept {p n : ℕ} (hp : (p,n) ∈ selectorLowConcreteOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
        maskPowers maskLevels readerCtx weightPowers M k) {off : ℕ} (ho : off < n) :
        produced.mem (p+off) = mem (p+off) :=
      hPreserved _ (by have := hReadPrefixFits p n hp; omega)
    have hLiveRegion {p n : ℕ} (hp : (p,n) ∈ selectorLowConcreteOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
        maskPowers maskLevels readerCtx weightPowers M k) : OracleWalshInitializedRange ready p n :=
      (hReaderLive p n hp).mono hLive
    let keep := fun z => z < min route (min lookupCtx routeCtx)
    obtain ⟨hBeforeN,hBeforeO,hBeforeΓ,hBeforeΞ,hBeforeP,_,_,hBeforeShiftL,hBeforeShiftR,_⟩ := readBeforeRoute
    obtain ⟨hWithinN,hWithinO,hWithinΓ,hWithinΞ,hWithinP,_,_⟩ := readReadPrefix
    have hKeep {p n : ℕ} (hb : p+n ≤ route) (hc : p+n ≤ min lookupCtx routeCtx) {j : ℕ}
        (hj : j < n) : keep (p+j) := by dsimp [keep]; omega
    have hΓ (a : Fin M) (b : Fin (M+k)) :
        produced.mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < M*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := gamma) (n := M*(M+k)) (by simp [selectorLowConcreteOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΓ a b
    have hΞ (a : Fin k) (b : Fin (M+k)) :
        produced.mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < k*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := xi) (n := k*(M+k)) (by simp [selectorLowConcreteOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΞ a b
    have hMaskFields : Seg produced.mem maskCtx [maskLevels,maskCount,maskKeys,maskPowers,maskPayload] := by
      intro z hz
      have hz' : z < 5 := hz
      rw [hKept (p := maskCtx) (n := 5) (by simp [selectorLowConcreteOperandReadRegions]) hz']
      interval_cases z <;> first | simpa using readMask0 | exact readMask1 | exact readMask2 | exact readMask3 | exact readMask4
    have hLoad' : Seg produced.mem readerCtx args := by
      intro z hz
      have hz' : z < 43 := hz
      exact (hKept (p := readerCtx) (n := 43) (by simp [selectorLowConcreteOperandReadRegions]) hz').trans (hLoad z hz)
    have hKeys' (z : ℕ) (hz : z < maskCount) : produced.mem (maskKeys+z) = mem (maskKeys+z) :=
      hKept (p := maskKeys) (n := maskCount) (by simp [selectorLowConcreteOperandReadRegions]) hz
    have hPayload' (z : ℕ) (hz : z < maskCount) : produced.mem (maskPayload+z) = mem (maskPayload+z) :=
      hKept (p := maskPayload) (n := maskCount) (by simp [selectorLowConcreteOperandReadRegions]) hz
    have hInner : ((2^M : ℕ) : ℤ) ≤ lim.word := by
      have hNat : 2^M ≤ (2^M)*(2^M) := Nat.le_mul_of_pos_right _ (by positivity)
      exact (Nat.cast_le.mpr hNat).trans readInnerPow
    have hWidthFit := readArgBounds (selectorPhysicalBandWidth good) (by simp)
    have hKFit := readLookupArgs k (by simp)
    refine oracleLightSelectorLowSourceGatedOperand_initialized right readerCode good normal opposite Γ Ξ
      shiftsL shiftsR translationL translationR keep (by omega) hN readNormal readMaskCtx readContextFit
      readSpace readFour readMaskCap hMaskFields
      (fun a b hab hb => by rw [hKeys' a (by omega),hKeys' b hb]; exact readMaskMono a b hab hb)
      readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay readMaskPowers
      (fun a ha => (hKept (p := maskPowers) (n := maskLevels) (by simp [selectorLowConcreteOperandReadRegions]) ha).trans
        (readMaskPow a ha))
      (fun a ha => by rw [hKeys' a ha]; exact readMaskKeysFit a ha)
      (fun a ha => by rw [hPayload' a ha]; exact readMaskPayFit a ha)
      (fun a ha => by rw [hKeys' a ha,hPayload' a ha]; exact readMaskSound a ha)
      (fun Q => let ⟨a,ha,heq⟩ := readMaskComplete Q; ⟨a,ha,(hKeys' a ha).trans heq⟩)
      hNLive hOLive
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (fun j hj => hKeep hBeforeN hWithinN hj) (fun j hj => hKeep hBeforeO hWithinO hj)
      (fun j hj => hKeep hBeforeΓ hWithinΓ hj) (fun j hj => hKeep hBeforeΞ hWithinΞ hj)
      (fun j hj => hKeep hBeforeP hWithinP hj)
      hO hΓ hΞ readOpp readGamma readXi hInner readOuterPow hKFit
      (fun z hz => (hKept (p := readerPowers) (n := M) (by simp [selectorLowConcreteOperandReadRegions]) hz).trans
        (readPowers z hz))
      readPowersRegion (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hCatalogL.mono hLive) (hCatalogR.mono hLive)
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      readDecodeWidth readDecodeLabels hWidthFit readMaxW readMaxL
      (readDecodePow.congr (fun z hz => hKept (p := decodePowers) (n := bits)
        (by simp [selectorLowConcreteOperandReadRegions]) (by simpa only [length_powList] using hz)))
      readDecodeRegion readDecodeFr readDecodeSep readShiftLRegion readShiftRRegion
      (fun a => (hKept (p := shiftTableL) (n := shiftsL.length) (by simp [selectorLowConcreteOperandReadRegions])
        a.isLt).trans (readShiftL a))
      (fun a => (hKept (p := shiftTableR) (n := shiftsR.length) (by simp [selectorLowConcreteOperandReadRegions])
        a.isLt).trans (readShiftR a))
      hBeforeShiftL hBeforeShiftR readRouteRegion readLookup readRouteDataSep readRouteSep
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      readBandBase readGroup readBlocks (by omega)
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowConcreteOperandReadRegions])) ?_ ?_ (selectorWalshPhysicalContextFrame_of_seg rfl hLoad') hRun
    · intro mask hMask z hz
      have hOffset := Nat.mul_le_mul_right (2^M : ℕ) hMask.le
      have hLeftWord : (((if right then leftBase else leftBase+mask*2^M) : ℕ) : ℤ) ≤ lim.word := by
        cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      have hRightWord : (((if right then rightBase+mask*2^M else rightBase) : ℕ) : ℤ) ≤ lim.word := by
        cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
      have hShiftLFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get translationL r))).isLt
      have hShiftRFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get translationR r))).isLt
      have hLF := translationL.isLt
      have hRF := translationR.isLt
      simp only [walshPhysicalRouteDescriptorWords,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals rw [abs_of_nonneg (by positivity)]
      all_goals first | exact hInner | exact hLeftWord | exact hRightWord | omega
    · intro hc hg
      dsimp only
      let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
      obtain ⟨hBound,hBits,hFit⟩ := hRanks hc hg
      have hCard : good.card ≤ selectorPhysicalBandWidth good := by
        unfold selectorPhysicalBandWidth
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have hMaskFits : ((selectorPhysicalGoodRank good suffix.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr ((selectorPhysicalGoodRank good suffix.1).isLt.le.trans hCard)).trans hWidthFit
      have hNormalFits : ((walshWordIndex k suffix.2.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr (walshWordIndex k suffix.2.1).isLt.le).trans readOuterPow
      have hSlice := walshPhysicalNativeSlice_lt good suffix.1 suffix.2.1
      refine ⟨hBound,hBits,hFit,?_,(Nat.cast_le.mpr hSlice.le).trans hWidthFit⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hMaskFits | exact hNormalFits | exact readArgBounds _ (by simp)

set_option maxHeartbeats 3500000 in
theorem selectorLowSourceGatedCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftBase rightBase leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx maskCount maskKeys maskPowers
      maskPayload readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    {Region : Type*} (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowConcreteOperandCode P pRead true)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+11 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readUnusedL : right = true → shiftsL.Nodup)
    (readUnusedR : right = false → shiftsR.Nodup)
    (readLeftSize : leftBase+good.card*2^M ≤ lim.space)
    (readRightSize : rightBase+good.card*2^M ≤ lim.space)
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoaded mem base good (walshTransformBand table))
    (readValue : ∀ (Q : ↥good) n f middle, |walshTransformBand table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+5 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readMask0 : mem maskCtx = (maskLevels : ℤ))
    (readMask1 : mem (maskCtx+1) = (maskCount : ℤ))
    (readMask2 : mem (maskCtx+2) = (maskKeys : ℤ))
    (readMask3 : mem (maskCtx+3) = (maskPowers : ℤ))
    (readMask4 : mem (maskCtx+4) = (maskPayload : ℤ))
    (readMaskMono : ∀ a b, a ≤ b → b < maskCount → mem (maskKeys+a) ≤ mem (maskKeys+b))
    (readMaskLevels : maskCount < 2^maskLevels)
    (readMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (readMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (readMaskKeys : maskKeys+maskCount ≤ lim.space)
    (readMaskPay : maskPayload+maskCount ≤ lim.space)
    (readMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (readMaskPow : ∀ a < maskLevels, mem (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (readMaskKeysFit : ∀ a < maskCount, |mem (maskKeys+a)| ≤ lim.word)
    (readMaskPayFit : ∀ a < maskCount, |mem (maskPayload+a)| ≤ lim.word)
    (readMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      mem (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (readMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → p+n ≤ fr) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshRegionalSourceGatedBand right table Γ shiftsL shiftsR translationL translationR regions sites cap
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftBase rightBase translationL.val translationR.val routeFr decodePowers bits right
    (if right then WalshPhysicalAxisOrdinalCatalogLoaded mem rightBase good shiftsR
      (fun Q q shift => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) shift)
    else WalshPhysicalAxisOrdinalCatalogLoaded mem leftBase good shiftsL
      (fun Q q shift => walshRegionalTranslationGood Γ Q.val regions sites cap (walshVectorEquiv M q) shift)) →
    (∀ q : Fin M → Bool,
      mem ((if right then leftBase else rightBase)+(walshWordIndex M q).val) =
        if right then (translationL.val : ℤ) else (translationR.val : ℤ)) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      leftTable = if right then leftBase else leftBase+
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val*2^M) →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      rightTable = if right then rightBase+
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val*2^M else rightBase) →
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →

    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+80)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite frequency masked args hLoadedCatalog hInactive readLeftSelect readRightSelect hLoad hRanks hOutput
  have readLeft : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q,
      mem (leftTable+(walshWordIndex M q).val) =
        if right then (translationL.val : ℤ) else (walshTranslationOrdinal shiftsL
          (fun q shift => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
            regions sites cap (walshVectorEquiv M q) shift) q : ℤ) := by
    intro hc hg q
    rw [readLeftSelect hc hg]
    cases right
    · exact hLoadedCatalog ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ q
    · exact hInactive q
  have readRight : ∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good) q,
      mem (rightTable+(walshWordIndex M q).val) =
        if right then (walshTranslationOrdinal shiftsR
          (fun q shift => walshRegionalTranslationGood Γ ⟨alignedNormalPrivate normal,hc⟩
            regions sites cap (walshVectorEquiv M q) shift) q : ℤ) else (translationR.val : ℤ) := by
    intro hc hg q
    rw [readRightSelect hc hg]
    cases right
    · exact hInactive q
    · exact hLoadedCatalog ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩ q
  refine selectorLowAlignedCartesianPhysicalOperand_meets 80 i o QN QO right run good Γ Ξ masked
    he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail
    ?_
  · intro mid hN hO hPreserved
    refine selectorLowConcreteOperand_sourceGated_of_frame_meets (μ := mem) (mem := mid)
      right run good table Γ Ξ normal opposite shiftsL shiftsR translationL translationR
      regions sites cap readerCode (by omega) hN hO
      readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
      readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readUnusedL readUnusedR readLeft readRight
      readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
      readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
      readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
      readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readLeftSelect readRightSelect readLeftSize readRightSize readMaskCtx readMaskCap readMask0 readMask1
      readMask2 readMask3 readMask4 readMaskMono readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay
      readMaskPowers readMaskPow readMaskKeysFit readMaskPayFit readMaskSound readMaskComplete readContextFit readLarge readWeightPow
      readWeightRegion readFr readRun readWeight
      hLoad hRanks hOutput ?_
    intro p n hRegion off hOff
    exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)

set_option maxHeartbeats 3500000 in
theorem oracleLightSelectorLowNativeCartesianOperand_initialized {lim : Limits} {P : Program}
    {d t entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx capL capR readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ} {out : State} {live : Set ℤ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (hQN : QN ∈ good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowNativeOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+10 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readLeft : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (readRight : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoadedOf mem base order table)
    (readValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+2 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readPhase : Seg mem maskCtx (walshFixedPhaseMaskFields order ⟨QN,hQN⟩))
    (readPhaseKeyWord : |selectorFiniteMaskKey QN.val| ≤ lim.word)
    (readPhaseRankWord : ((order ⟨QN,hQN⟩).val : ℤ)+1 ≤ lim.word)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowNativeOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx readerCtx weightPowers M k → p+n ≤ fr)
    (hPowersLive : OracleWalshInitializedRange live powers bits)
    (hScatterLive : OracleWalshInitializedRange live scatterCtx 6)
    (hLocNLive : OracleWalshInitializedRange live locN (M+k : ℕ))
    (hLocOLive : OracleWalshInitializedRange live locO (M+k : ℕ))
    (hReaderLive : ∀ p n, (p,n) ∈ selectorLowNativeOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx readerCtx weightPowers M k → OracleWalshInitializedRange live p n)
    (h : Exec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get translationL) (shiftsR.get translationR))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR translationL translationR capL capR)
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftTable rightTable translationL.val translationR.val routeFr decodePowers bits right
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = QN),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSuffixRankOf order
          (walshAcceptedNormalSuffix good normal hc (hg.symm ▸ hQN) frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood {QN} normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right {QN} Γ Ξ masked normal opposite)| ≤ lim.word) →

    ∃ final, OracleNativeInitializedExec lim P d (selectorLowCartesianOperandBody pWords pRead)
      ⟨frame ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1),mem⟩ out t live final ∧
      t ≤ selectorLowCartesianOperandTime M k a rankBits bits 0 ∧
      out.loc 0 = selectorLowRawBlock (selectorLowAlignedRaw right run {QN} Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out.mem fr := by
  intro w normal opposite frequency masked args hLoad hRanks hOutput
  have hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word := by
    let digit (i : ℕ) : ℕ :=
      if h : i < M+k then if ⟨i,h⟩ ∈ alignedNormalPrivate normal then 1 else 0 else 0
    have hKey := selectorKeyRank_lt (fun _ => 2) digit (M+k)
      (fun i hi => by simp only [digit,dif_pos hi]; split <;> decide)
    rw [selectorBinaryKeySpace] at hKey
    change |(selectorKeyRank (fun _ => 2) digit (M+k) : ℤ)| ≤ lim.word
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr hKey.le).trans readMaskCap
  refine oracleLightSelectorLowPhaseCartesianOperand_initialized i o QN QO right run Γ Ξ masked
    readerCode he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout hScratch hTail
    hPowersLive hScatterLive hLocNLive hLocOLive h ?_ ?_
  · intro mid hN hO hPreserved
    refine selectorLowNativeOperand_of_frame_meets (μ := mem) (mem := mid)
      right run good order table ⟨QN,hQN⟩ Γ Ξ normal opposite QL QR shiftsL shiftsR translationL translationR
      capL capR readerCode (by omega) hN hO
      readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
      readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readLeft readRight
      readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
      readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
      readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
      readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readMaskCtx readMaskCap
      (walshFixedPhaseMaskFields_get order ⟨QN,hQN⟩ readPhase).1
      (walshFixedPhaseMaskFields_get order ⟨QN,hQN⟩ readPhase).2
      readPhaseKeyWord hKeyWord readPhaseRankWord readContextFit readLarge readWeightPow
      readWeightRegion readFr readRun readWeight
      (selectorWalshPhysicalContextFrame_of_seg rfl hLoad) hRanks hOutput ?_
    intro p n hRegion off hOff
    exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


  · intro produced after work ready hLive hNLive hOLive hN hO hPreserved hRun
    have hKept {p n : ℕ} (hp : (p,n) ∈ selectorLowNativeOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx readerCtx weightPowers M k) {off : ℕ} (ho : off < n) :
        produced.mem (p+off) = mem (p+off) :=
      hPreserved _ (by have := hReadPrefixFits p n hp; omega)
    have hLiveRegion {p n : ℕ} (hp : (p,n) ∈ selectorLowNativeOperandReadRegions
        gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
        shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx readerCtx weightPowers M k) : OracleWalshInitializedRange ready p n :=
      (hReaderLive p n hp).mono hLive
    let keep := fun z => z < min route (min lookupCtx routeCtx)
    obtain ⟨hBeforeN,hBeforeO,hBeforeΓ,hBeforeΞ,hBeforeP,_,_,hBeforeShiftL,hBeforeShiftR,_⟩ := readBeforeRoute
    obtain ⟨hWithinN,hWithinO,hWithinΓ,hWithinΞ,hWithinP,_,_⟩ := readReadPrefix
    have hKeep {p n : ℕ} (hb : p+n ≤ route) (hc : p+n ≤ min lookupCtx routeCtx) {j : ℕ}
        (hj : j < n) : keep (p+j) := by dsimp [keep]; omega
    have hΓ (a : Fin M) (b : Fin (M+k)) :
        produced.mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < M*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := gamma) (n := M*(M+k)) (by simp [selectorLowNativeOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΓ a b
    have hΞ (a : Fin k) (b : Fin (M+k)) :
        produced.mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ) := by
      have hb := Nat.mul_le_mul_right (M+k) (Nat.succ_le_of_lt a.isLt)
      rw [Nat.succ_mul] at hb
      have hLt : a.val*(M+k)+b.val < k*(M+k) := by have := b.isLt; omega
      rw [Nat.add_assoc,hKept (p := xi) (n := k*(M+k)) (by simp [selectorLowNativeOperandReadRegions]) hLt]
      simpa only [Nat.add_assoc] using readΞ a b
    have hPhase : Seg produced.mem maskCtx (walshFixedPhaseMaskFields order ⟨QN,hQN⟩) :=
      readPhase.congr (fun z hz =>
        hKept (p := maskCtx) (n := 2) (by simp [selectorLowNativeOperandReadRegions])
          (by simpa [walshFixedPhaseMaskFields] using hz))
    have hLoad' : Seg produced.mem readerCtx args := by
      intro z hz
      have hz' : z < 43 := hz
      exact (hKept (p := readerCtx) (n := 43) (by simp [selectorLowNativeOperandReadRegions]) hz').trans (hLoad z hz)
    have hInner : ((2^M : ℕ) : ℤ) ≤ lim.word := by
      have hNat : 2^M ≤ (2^M)*(2^M) := Nat.le_mul_of_pos_right _ (by positivity)
      exact (Nat.cast_le.mpr hNat).trans readInnerPow
    have hWidthFit := readArgBounds (selectorPhysicalBandWidth good) (by simp)
    have hKFit := readLookupArgs k (by simp)
    refine oracleLightSelectorLowNativeOperand_initialized right readerCode good order ⟨QN,hQN⟩ normal opposite Γ Ξ
      shiftsL shiftsR translationL translationR keep (by omega) hN readNormal readMaskCtx readContextFit
      readSpace readFour readMaskCap hPhase readPhaseKeyWord hKeyWord readPhaseRankWord
      hNLive hOLive
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (fun j hj => hKeep hBeforeN hWithinN hj) (fun j hj => hKeep hBeforeO hWithinO hj)
      (fun j hj => hKeep hBeforeΓ hWithinΓ hj) (fun j hj => hKeep hBeforeΞ hWithinΞ hj)
      (fun j hj => hKeep hBeforeP hWithinP hj)
      hO hΓ hΞ readOpp readGamma readXi hInner readOuterPow hKFit
      (fun z hz => (hKept (p := readerPowers) (n := M) (by simp [selectorLowNativeOperandReadRegions]) hz).trans
        (readPowers z hz))
      readPowersRegion (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      readDecodeWidth readDecodeLabels hWidthFit readMaxW readMaxL
      (readDecodePow.congr (fun z hz => hKept (p := decodePowers) (n := bits)
        (by simp [selectorLowNativeOperandReadRegions]) (by simpa only [length_powList] using hz)))
      readDecodeRegion readDecodeFr readDecodeSep readShiftLRegion readShiftRRegion
      (fun a => (hKept (p := shiftTableL) (n := shiftsL.length) (by simp [selectorLowNativeOperandReadRegions])
        a.isLt).trans (readShiftL a))
      (fun a => (hKept (p := shiftTableR) (n := shiftsR.length) (by simp [selectorLowNativeOperandReadRegions])
        a.isLt).trans (readShiftR a))
      hBeforeShiftL hBeforeShiftR readRouteRegion readLookup readRouteDataSep readRouteSep
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      (fun z hz => by dsimp [keep] at hz; unfold Outside; omega)
      readBandBase readGroup readBlocks (by omega)
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions]))
      (hLiveRegion (by simp [selectorLowNativeOperandReadRegions])) ?_ ?_ (selectorWalshPhysicalContextFrame_of_seg rfl hLoad') hRun
    · intro z hz
      have hShiftLFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get translationL r))).isLt
      have hShiftRFit := (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get translationR r))).isLt
      have hLF := translationL.isLt
      have hRF := translationR.isLt
      simp only [walshPhysicalRouteDescriptorWords,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals rw [abs_of_nonneg (by positivity)]
      all_goals first | exact hInner | omega
    · intro hc hg hBlock
      dsimp only
      let suffix := walshAcceptedNormalSuffix good normal hc hg frequency
      obtain ⟨hBound,hBits,hFit⟩ := hRanks hc hBlock
      have hCard : good.card ≤ selectorPhysicalBandWidth good := by
        unfold selectorPhysicalBandWidth
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have hMaskFits : ((order suffix.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr ((order suffix.1).isLt.le.trans hCard)).trans hWidthFit
      have hNormalFits : ((walshWordIndex k suffix.2.1).val : ℤ) ≤ lim.word :=
        (Nat.cast_le.mpr (walshWordIndex k suffix.2.1).isLt.le).trans readOuterPow
      have hSlice := walshPhysicalNativeSliceOf_lt good order suffix.1 suffix.2.1
      refine ⟨hBound,hBits,hFit,?_,(Nat.cast_le.mpr hSlice.le).trans hWidthFit⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hMaskFits | exact hNormalFits | exact readArgBounds _ (by simp)

end APSPResearch

end

/-! ### merged from `OracleLightHighDictionarySeedReader` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate

theorem oracleLightSeedDescriptorState_of_seg
    {mem : ℕ → ℤ} {records row digits L powers ctx : ℕ}
    (right : Bool) (run : ℤ)
    (hSeg : Seg mem (records+7*row)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L row)
        (selectorHighDictionaryRawOppositePtr right digits L row) L right run powers ctx)) :
    oracleLightSeedDescriptorState mem records row =
      ⟨frame (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits L row)
        (selectorHighDictionaryRawOppositePtr right digits L row) L right run powers ctx),mem⟩ := by
  unfold oracleLightSeedDescriptorState
  congr 2
  apply List.ext_getElem
  · simp [walshWeightedReadWords]
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,← Nat.cast_ofNat,← Nat.cast_mul,← Nat.cast_add,
    ← Nat.cast_add,Int.toNat_natCast]
  exact hSeg.get hj

theorem oracleLightHighDictionarySeedRow_live
    {r : Set ℤ} {digits L row : ℕ} (right : Bool)
    (hRow : oracleLightDenseSpan r (digits+((L+L : ℕ) : ℤ)*row) ((L+L : ℕ) : ℤ)) :
    OracleWalshInitializedRange r (selectorHighDictionaryRawNormalPtr right digits L row) L ∧
      OracleWalshInitializedRange r (selectorHighDictionaryRawOppositePtr right digits L row) L := by
  have hFirst : OracleWalshInitializedRange r (digits+((L+L : ℕ) : ℤ)*row) L :=
    fun i hi hj => hRow i hi (by push_cast; omega)
  have hSecond : OracleWalshInitializedRange r (digits+((L+L : ℕ) : ℤ)*row+L) L := by
    intro i hi hj
    simpa [add_assoc] using hRow ((L : ℤ)+i) (by omega) (by push_cast; omega)
  cases right
  · exact ⟨by simpa [selectorHighDictionaryRawNormalPtr,Nat.cast_add,Nat.cast_mul] using hFirst,
      by simpa [selectorHighDictionaryRawOppositePtr,Nat.cast_add,Nat.cast_mul] using hSecond⟩
  · exact ⟨by simpa [selectorHighDictionaryRawNormalPtr,Nat.cast_add,Nat.cast_mul] using hSecond,
      by simpa [selectorHighDictionaryRawOppositePtr,Nat.cast_add,Nat.cast_mul] using hFirst⟩

/-- Recover the checked physical reader's native start state and its three
newly initialized spans directly from a generated descriptor and raw tape. -/
theorem oracleLightHighDictionaryReadGeneratedRow_initialized
    {lim : Limits} {P : Program} {d t records digits M k binLen powers ctx : ℕ}
    {mem : ℕ → ℤ} {out : State} {r : Set ℤ} {operand : Stmt}
    (right : Bool) (run : ℤ) (j : Fin (12^(M+k)))
    (hSeg : Seg mem (records+7*j.val)
      (walshWeightedReadWords (selectorHighDictionaryRawNormalPtr right digits (M+k) j.val)
        (selectorHighDictionaryRawOppositePtr right digits (M+k) j.val) (M+k) right run powers ctx))
    (hRow : oracleLightDenseSpan r (digits+((((M+k)+(M+k)) : ℕ) : ℤ)*j.val)
      ((((M+k)+(M+k)) : ℕ) : ℤ))
    (hBinary : oracleLightDenseSpan r powers binLen) (hBin : M+k < binLen)
    (h : Exec lim P d operand (oracleLightSeedDescriptorState mem records j.val) out t)
    (hReader :
      let L := M+k
      let n := selectorHighDictionaryRawNormalPtr right digits L j.val
      let o := selectorHighDictionaryRawOppositePtr right digits L j.val
      let args := walshWeightedReadWords n o L right run powers ctx
      OracleWalshInitializedRange r n L → OracleWalshInitializedRange r o L →
      OracleWalshInitializedRange r powers ((L+1 : ℕ) : ℤ) →
      Exec lim P d operand ⟨frame args,mem⟩ out t →
      ∃ final, OracleNativeInitializedExec lim P d operand ⟨frame args,mem⟩ out t r final) :
    ∃ final, OracleNativeInitializedExec lim P d operand
      (oracleLightSeedDescriptorState mem records j.val) out t r final := by
  have hState := oracleLightSeedDescriptorState_of_seg right run hSeg
  rw [hState] at h ⊢
  obtain ⟨hN,hO⟩ := oracleLightHighDictionarySeedRow_live right hRow
  exact hReader hN hO (fun i hi he => hBinary i hi (he.trans_le (by omega))) h

set_option maxHeartbeats 3000000 in
theorem oracleLightHighDictionaryConcreteSeedReader_initialized
    {lim : Limits} {P : Program}
    {d t entry records digits binLen M k weightPowers ctx maskCtx levels count keys maskPowers payload
      gamma xi band route arena side blocks block bands stride lookupCtx routeCtx shiftTableL shiftTableR
      xorPowers leftTable rightTable routeFr decodePowers bits V base : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {run : ℤ} (right : Bool)
    (C : SelectorLowConcreteOperandCode P entry)
    (good : Finset (WalshBandBlock M k)) (row : Fin (12^(M+k)))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (keep : ℕ → Prop)
    (hDepth : d+9 < lim.depth)
     (hMaskFit : maskCtx+5 ≤ lim.space)
    (hCtxFit : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : (4 : ℤ) ≤ lim.word)
    (hCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hMaskFields : Seg μ maskCtx [levels,count,keys,maskPowers,payload])
    (hMono : ∀ a b, a ≤ b → b < count → μ (keys+a) ≤ μ (keys+b))
    (hLevels : count < 2^levels) (hLevelFit : (levels : ℤ) ≤ lim.word)
    (hFit : (count+2^levels : ℕ) ≤ lim.word)
    (hKeys : keys+count ≤ lim.space) (hPay : payload+count ≤ lim.space) (hPowers : maskPowers+levels ≤ lim.space)
    (hPow : ∀ a < levels, μ (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (hKeysFit : ∀ a < count, |μ (keys+a)| ≤ lim.word)
    (hPayFit : ∀ a < count, |μ (payload+a)| ≤ lim.word)
    (hSound : ∀ a < count, ∃ Q : ↥good, μ (keys+a) = selectorFiniteMaskKey Q.val.val ∧
      μ (payload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (hComplete : ∀ Q : ↥good, ∃ a < count, μ (keys+a) = selectorFiniteMaskKey Q.val.val)
    (hReaderContextLive : OracleWalshInitializedRange r ctx 43)
    (hMaskContextLive : OracleWalshInitializedRange r maskCtx 5)
    (hKeysLive : OracleWalshInitializedRange r keys count)
    (hPayloadLive : OracleWalshInitializedRange r payload count)
    (hMaskPowersLive : OracleWalshInitializedRange r maskPowers levels)
    (hGammaKeep : ∀ j < M*(M+k), keep (gamma+j))
    (hXiKeep : ∀ j < k*(M+k), keep (xi+j))
    (hPowerKeep : ∀ j < M, keep (xorPowers+j))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hGammaFit : gamma+M*(M+k) ≤ lim.space) (hXiFit : xi+k*(M+k) ≤ lim.space)
    (hInner : ((2^M : ℕ) : ℤ) ≤ lim.word) (hOuter : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hKFit : (k : ℤ) ≤ lim.word)
    (hPowerVals : ∀ n < M, μ (xorPowers+n) = ((2^n : ℕ) : ℤ))
    (hPowerFit : xorPowers+M ≤ lim.space)
    (hXorPowersLive : OracleWalshInitializedRange r xorPowers M)
    (hLeft : OracleWalshInitializedRange r leftTable ((2^M : ℕ) : ℤ))
    (hRight : OracleWalshInitializedRange r rightTable ((2^M : ℕ) : ℤ))
    (hGamma : OracleWalshInitializedRange r gamma ((M*(M+k) : ℕ) : ℤ))
    (hXi : OracleWalshInitializedRange r xi ((k*(M+k) : ℕ) : ℤ))
    (hBandLive : OracleWalshInitializedRange r base (((2^M*2^M)*selectorPhysicalBandWidth good : ℕ) : ℤ))
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V routeFr)
    (hLabels : Emod.Pre lim (2^k) V routeFr)
    (hWidthFit : (selectorPhysicalBandWidth good : ℤ) ≤ lim.word)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hDecodePow : Seg μ decodePowers (powList 2 bits))
    (hDecodeRegion : decodePowers+bits ≤ routeFr)
    (hRouteFit : route+4 ≤ routeFr) (hDecodeSep : Apart decodePowers bits route 4)
    (hShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (hShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (hShiftL : ∀ a : Fin shiftsL.length, μ (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (hShiftR : ∀ b : Fin shiftsR.length, μ (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (hShiftLBefore : shiftTableL+shiftsL.length ≤ route)
    (hShiftRBefore : shiftTableR+shiftsR.length ≤ route)
    (hRouteCtxFit : routeCtx+10 ≤ lim.space) (hLookupCtxFit : lookupCtx+3 ≤ lim.space)
    (hRouteAllocApart : Apart route 3 routeCtx 10) (hAllocLookupApart : Apart routeCtx 10 lookupCtx 3)
    (hKeepDecode : ∀ z, keep z → z < routeFr ∧ Outside route 4 z)
    (hKeepAlloc : ∀ z, keep z → Outside routeCtx 10 z)
    (hKeepLookup : ∀ z, keep z → Outside lookupCtx 3 z)
    (hBase : base = arena+((side*blocks+block)*bands+band)*stride)
    (hGroupFit : (((side*blocks+block)*bands+band : ℕ) : ℤ) ≤ lim.word)
    (hBlocksFit : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (hBaseFit : (base : ℤ) ≤ lim.word)
    (hDecodeLive : OracleWalshInitializedRange r decodePowers bits)
    (hShiftLLive : OracleWalshInitializedRange r shiftTableL shiftsL.length)
    (hShiftRLive : OracleWalshInitializedRange r shiftTableR shiftsR.length)
    (hFieldFit : ∀ z ∈ walshPhysicalRouteDescriptorWords M (2^M)
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get i r))).val
      (walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get j r))).val
      xorPowers leftTable rightTable i.val j.val lookupCtx, |z| ≤ lim.word)
    (hDigitRegion : digits+((M+k)+(M+k))*12^(M+k) ≤ lim.space)
    (hDigitKeep : ∀ z, digits ≤ z → z < digits+((M+k)+(M+k))*12^(M+k) → keep z)
    (hRows : ∀ (r : Fin (12^(M+k))) (i : Fin ((M+k)+(M+k))),
      μ (digits+((M+k)+(M+k))*r.val+i.val) =
        ((selectorHighDictionaryRawOrder (M+k) (!right) r i).val : ℤ))
    (hRowLive : oracleLightDenseSpan r (digits+((((M+k)+(M+k)) : ℕ) : ℤ)*row.val)
      ((((M+k)+(M+k)) : ℕ) : ℤ))
    (hBinary : oracleLightDenseSpan r weightPowers binLen)
    (hBin : M+k < binLen)
    (hBand : band < bands)
    (hV : bands*selectorPhysicalBandWidth good ≤ V+1)
    (hBits : bands*selectorPhysicalBandWidth good ≤ 2^bits)
    (hWord : ((bands*selectorPhysicalBandWidth good : ℕ) : ℤ) ≤ lim.word)
    (hArgFit : ∀ z ∈ ([arena,side,blocks,block,bands,band,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (z : ℤ) ≤ lim.word) :
    let normalPtr := selectorHighDictionaryRawNormalPtr right digits (M+k) row.val
    let oppositePtr := selectorHighDictionaryRawOppositePtr right digits (M+k) row.val
    let args := walshLocatorPhysicalArgs normalPtr oppositePtr M k maskCtx gamma xi band
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR xorPowers leftTable rightTable i.val j.val routeFr decodePowers bits right
    (∀ i < 43, i ≠ 0 → i ≠ 25 → i ≠ 4 → i ≠ 26 → i ≠ 31 →
      μ (ctx+i) = frame args i) →
    Seg μ (records+7*row.val) (walshWeightedReadWords normalPtr oppositePtr (M+k) right run weightPowers ctx) →
    Exec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      (oracleLightSeedDescriptorState μ records row.val) out t →
    ∃ final, OracleNativeInitializedExec lim P d (walshGlobalOperandBody C.pCount C.pGood C.pContextRead)
      (oracleLightSeedDescriptorState μ records row.val) out t r final := by
  intro normalPtr oppositePtr args hContext hSeg hRun
  let w := selectorHighDictionaryPhysicalRawWord right (selectorHighDictionaryRawOrder (M+k) (!right) row)
  have hCells (a : Fin (M+k)) := selectorHighDictionaryRawDescriptor_digits right μ digits hRows row a
  have hPtrs := selectorHighDictionarySeedPointers_le right row hDigitRegion
  have hReady := oracleLightHighDictionarySeedRow_live right hRowLive
  have hWeightReady : OracleWalshInitializedRange r weightPowers (M+k+1 : ℕ) :=
    fun z hz hz' => hBinary z hz (hz'.trans_le (by omega))
  have hNBase : digits ≤ normalPtr := by unfold normalPtr selectorHighDictionaryRawNormalPtr; omega
  have hOBase : digits ≤ oppositePtr := by unfold oppositePtr selectorHighDictionaryRawOppositePtr; omega
  have hNEnd := (selectorHighDictionarySeedPointers_le right row
    (le_refl (digits+((M+k)+(M+k))*12^(M+k)))).1
  have hOEnd := (selectorHighDictionarySeedPointers_le right row
    (le_refl (digits+((M+k)+(M+k))*12^(M+k)))).2
  change normalPtr+(M+k) ≤ digits+((M+k)+(M+k))*12^(M+k) at hNEnd
  change oppositePtr+(M+k) ≤ digits+((M+k)+(M+k))*12^(M+k) at hOEnd
  have hNormalKept a (ha : a < M+k) : keep (normalPtr+a) :=
    hDigitKeep _ (by omega) (by omega)
  have hOppositeKept a (ha : a < M+k) : keep (oppositePtr+a) :=
    hDigitKeep _ (by omega) (by omega)
  rw [oracleLightSeedDescriptorState_of_seg right run hSeg] at hRun ⊢
  refine oracleLightSelectorLowConcreteOperand_initialized right C good w.1 w.2 Γ Ξ
    shiftsL shiftsR i j keep
    hDepth (fun i => (hCells i).1) hPtrs.1 hMaskFit hCtxFit hSpace hFour
    hCap hMaskFields hMono hLevels hLevelFit hFit hKeys
    hPay hPowers hPow hKeysFit hPayFit hSound hComplete
    hReady.1 hReady.2 hWeightReady hReaderContextLive hMaskContextLive hKeysLive hPayloadLive
    hMaskPowersLive hNormalKept hOppositeKept hGammaKeep hXiKeep hPowerKeep (fun i => (hCells i).2)
    hΓ hΞ hPtrs.2 hGammaFit hXiFit hInner hOuter
    hKFit hPowerVals hPowerFit hXorPowersLive hLeft hRight hGamma
    hXi hBandLive hWidth hLabels hWidthFit hMaxW hMaxL
    hDecodePow hDecodeRegion hRouteFit hDecodeSep hShiftLRegion hShiftRRegion hShiftL
    hShiftR hShiftLBefore hShiftRBefore hRouteCtxFit hLookupCtxFit hRouteAllocApart hAllocLookupApart
    hKeepDecode hKeepAlloc hKeepLookup hBase hGroupFit hBlocksFit hBaseFit
    hDecodeLive hShiftLLive hShiftRLive hFieldFit
    ?_ hContext hRun
  intro hc hg
  dsimp only
  let suffix := walshAcceptedNormalSuffix good w.1 hc hg (walshRawAddress Ξ w.2 1)
  obtain ⟨hRank,hRankBits,hRankFit⟩ :=
    selectorHighDictionarySeedRankBounds good hBand hV hBits hWord w.1 _ hc hg
  have hCard : good.card ≤ selectorPhysicalBandWidth good := by
    unfold selectorPhysicalBandWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hMi := (Nat.cast_le.mpr ((selectorPhysicalGoodRank good suffix.1).isLt.le.trans hCard)).trans hWidthFit
  have hNr := (Nat.cast_le.mpr (walshWordIndex k suffix.2.1).isLt.le).trans hOuter
  have hSlice := walshPhysicalNativeSlice_lt good suffix.1 suffix.2.1
  refine ⟨hRank,hRankBits,hRankFit,?_,(Nat.cast_le.mpr hSlice.le).trans hWidthFit⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact hMi | exact hNr | exact hArgFit _ (by simp)

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `pack`: the stage `frontierH2Q3K_pack_done`

Status: proved (no sub-skeleton needed). Code `FrontierH2_Q3_DictBankPackCode`, the cell cap
and descriptor frame `FrontierH2_Q3_DictBankPackPost` (`h2Q3K_guard` is
`h2Q3K_guard_done`, `h2Q3K_cellCap` is `h2Q3K_cellCap_done`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The pack stage: one constant-size record. -/
def h2q3kpStage (Q : H2MDictReq) (ps : PlanStage) :
    H2QStage (H2Q3KFilled Q ps) (H2Q3DBanked Q ps) where
  lib _ := [h2q3kpBody]
  entry := 0
  K := 200
  N := 0
  g := fun _ => 0
  need _ := ⟨100, 3, 1⟩
  need_poly := ⟨7, 0, fun pars => ⟨by simp [polyBound], by simp [polyBound], by simp [polyBound]⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rw, frw, r₁, fr₁, dsc, ra, fra, bank, D, e, hSeg, hSpan, hfrw, hfra, hrfr, hW, hAt,
      hZ⟩ := hPre
    have hAt0 := hAt
    obtain ⟨ctx, -, -, -, -, hrb, hbf, -⟩ := hAt0
    have hW0 := hW
    obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
    have hw : (100 : ℤ) ≤ lim.word := by have := hNeed.word; simpa using this
    have hcells : fr+3 ≤ lim.space := hNeed.cells
    have hS : Std lim := ⟨hNeed.space, hw⟩
    have hbody : P[base+0]? = some h2q3kpBody := by
      rw [hInst 0 (by simp)]; simp
    have key := h2q3kp_run (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw) (ra := ra)
      (dsc := dsc) (mem := mem) (live := live) hS hcells hrfr (by omega)
      (by simpa using h2q3m1_seg_get hSeg 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 2 (by simp))
      (h2q3m6_span_mem hSpan 1 (by norm_num)) (h2q3m6_span_mem hSpan 2 (by norm_num))
      (by simpa using h2q3m1_seg_get hSegW 2 (by simp))
      (h2q3m6_span_mem hSpanW 2 (by norm_num))
    obtain ⟨σ', t, live', hex, ht, hl0, hLive, hSeg', hSp', hout⟩ := key
    have hSame : ∀ z < fr, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
    have hSpan' : oracleLightDenseSpan live' fr 3 := h2q3m6_span_of fun i hi => hSp' i hi
    have hI : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    refine ⟨h2q3kpBody, by simpa using hbody, σ', t, live', fr, fr+3, ?_, hex, hl0, le_rfl,
      by omega, le_rfl, ?_, ?_, hSame, ?_⟩
    · unfold h2Clock
      have := Nat.le_mul_of_pos_right 200 (Nat.succ_pos (h2Env (foldedScratchOracleTask.pars x)))
      have h2 : t ≤ 200 := ht
      show t ≤ 200*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      omega
    · simpa using h2q3m1_seg_get hSeg' 0 (by simp)
    · simpa using hSp' 0 (by norm_num)
    · refine ⟨ra, fra, dsc, { D with bank := bank }, e, hSeg', hSpan', by omega, le_rfl,
        H2ADictAt.frame hAt (fun z hz => hSame z (by omega)) hLive,
        H2ADictNat.frame (h2q3kp_nat_mono hNat (by omega)) hSame hLive, ?_, hFacts.2.2.1, hPack⟩
      exact (h2q3kp_cap hAt hZ hI hvol (by omega)).frame hSame

/-- (pack, native S) -/
theorem frontierH2Q3K_pack_done : type_of% @frontierH2Q3K_pack :=
  fun Q ps => ⟨h2q3kpStage Q ps⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3K_pack_done

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9L` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the query-word table of the descriptor
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `qwTab` of the descriptor (`dsc+7`), with the letters of the query words. -/
theorem h2q3g9_nat {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc r₀ : ℕ}
    (h : H2ADictNat D e mem live dsc r₀) :
    ∃ qw : ℕ, mem (dsc+7) = qw ∧ ((dsc+7 : ℕ) : ℤ) ∈ live ∧ dsc+9 ≤ r₀ ∧
      qw+h2QReqs x hp*h2QSites x hp ≤ r₀ ∧
      oracleLightDenseSpan live qw ((h2QReqs x hp*h2QSites x hp : ℕ) : ℤ) ∧
      ∀ z : Fin (h2QReqs x hp), ∀ j < h2QSites x hp,
        mem (qw+z.val*h2QSites x hp+j) = (h2q3gWord D e z j : ℤ) := by
  letI := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hrest⟩ := h
  refine ⟨qwTab, h2q3gk4_seg_get hSeg (i := 7) (by simp), ?_, hdf, b6, by simpa using d6, ?_⟩
  · have := hd 7 (by positivity) (by norm_num); simpa using this
  · intro z j hj
    have := hqw z (e.symm ⟨j, hj⟩)
    simp only [Equiv.apply_symm_apply] at this
    simp only [h2q3gWord, dif_pos hj]
    exact this

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9M` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: from the tail post to `H2Q3GRes`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Raising the frontier of the descriptor. -/
theorem h2q3g9_nat_raise {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc fr fr' : ℕ}
    (h : H2ADictNat D e mem live dsc fr) (hle : fr ≤ fr') : H2ADictNat D e mem live dsc fr' := by
  letI := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hrest⟩ := h
  exact ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf.trans hle, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1.trans hle, d1, b2.trans hle, d2, b3.trans hle, d3, b4.trans hle,
    d4, b5.trans hle, d5, b6.trans hle, d6, hrest⟩

/-- The old formats on the new memory. -/
theorem h2q3g9_old (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    (hbelow : ∀ z < o.fr₀, mem' z = mem z) (hlive : live ⊆ live') {rc : ℕ} (hrc : o.fr₀ ≤ rc) :
    H2ADictAt ps o.D lim hn source plan b hb mem' live' o.ra o.fra ∧
    H2ADictNat o.D o.e mem' live' o.dsc rc ∧ H2ADictCellCap o.D mem' rc ∧
    selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D) := by
  obtain ⟨hseg, hdense, hfra, hr3, hAt, hNat, hCap, hcut, hPack⟩ := hrec
  refine ⟨hAt.frame (fun z hz => hbelow z (by omega)) hlive, ?_, ?_, hcut, hPack⟩
  · exact h2q3g9_nat_raise (hNat.frame (fun z hz => hbelow z (by omega)) hlive) (by omega)
  · obtain ⟨c1, c2, c3⟩ := hCap
    refine ⟨by omega, fun j hj => ?_, c3⟩
    rw [hbelow _ (by have := hj; omega)]
    exact c2 j hj

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9N` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the result `H2Q3GRes` from the tail post
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_res (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    {σ σ' : State} {r r' : Set ℤ} (wd : ℕ → ℕ → ℕ)
    (hbelow : ∀ y, y < o.fr₀ → σ'.mem y = mem y) (hlive : live ⊆ r')
    (hwd : ∀ z : Fin (h2QReqs x hp), wd z.val = h2q3gWord o.D o.e z)
    (hP : h2q3g9TailPost C (h2QSites x hp) (h2QReqs x hp) (2*mid x hp)
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).F (h2q3gPlan C Q.F x.n (h2QSites x hp)).T
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).nmax
      o.ra o.dsc o.fr₀ wd σ σ' r r') :
    let pl := h2q3gPlan C Q.F x.n (h2QSites x hp)
    H2Q3GRes C Q ps o lim hn source plan b hb σ'.mem r'
      (o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2))
      (o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2)+4) := by
  unfold H2Q3GRes H2Q3GTabsAt
  dsimp only
  generalize h2q3gPlan C Q.F x.n (h2QSites x hp) = pl at hP ⊢
  obtain ⟨l0, hb0, hs, hseg, hdh, hrow, hdr, hpick, hdp, hunit, hdu, m0, m1, m2, m3, hmem⟩ := hP
  have hr3 := hrec.2.2.2.1
  have hfra := hrec.2.2.1
  obtain ⟨hAt, hNat, hCap, hcut, hPack⟩ := h2q3g9_old C Q ps hrec hbelow hlive
    (rc := o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2)) (by omega)
  refine ⟨o.fr₀, ?_, ?_, by omega, by omega, hAt, hNat, hCap, hcut, hPack,
    o.fr₀+15, o.fr₀+15+pl.T*h2QSites x hp, o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp,
    hseg, hdh, by omega, ?_, ?_, ?_, by omega, ?_, by omega, ?_, by omega, ?_⟩
  · intro i hi
    have hi4 : i < 4 := by simpa using hi
    interval_cases i
    · simpa using m0
    · simpa using m1
    · simpa using m2
    · simpa using m3
  · exact h2q3g9_dense_of_mem hmem
  · intro τ hτ i hi
    exact hrow τ hτ i hi
  · intro z
    rw [hpick z.val z.2, hwd z]
  · intro τ hτ f hf k hk
    exact hunit τ hτ f hf k hk
  · simpa using hdr
  · exact hdp
  · simpa using hdu

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9O` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the key theorem (whole body)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_nmax_le (C : MixCert) (F₀ n S : ℕ) : (h2q3gPlan C F₀ n S).nmax ≤ S := by
  unfold h2q3gPlan
  dsimp only
  split_ifs
  · exact k4_nmax_le _ _
  · exact le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3g9_key (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) (A : H2Q3GAddr)
    (hPl : H2Q3GPlanSpec C Q ps cp A P) (hRows : H2Q3GRowsSpec cw A P)
    (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3GObj x hp}
    (hrec : o.Rec Q ps lim hn source plan b hb mem live) (hS : Std lim)
    (hd : d+h2q3gDepth Q.F ≤ lim.depth) (hsp : o.fr₀+h2q3gCells C Q.F x hp ≤ lim.space)
    (hword : ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3g9Body A) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (100+((cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20)+
        (200+(100+(200+(((cw*h2q3gRowsTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+20)+
        ((h2QReqs x hp*(ck*h2q3gPickTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+80)+20)+
        ((cu*h2q3gUnitsTime (2*mid x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
          (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).T+20)+100)))))))))
      (fun σ' r' => ∃ rc : ℕ, σ'.loc 0 = rc ∧ o.fr₀ ≤ rc ∧ rc+4 ≤ o.fr₀+h2q3gCells C Q.F x hp ∧
        σ'.mem rc = ((rc+4 : ℕ) : ℤ) ∧ ((rc : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = mem z) ∧
        H2Q3GRes C Q ps o lim hn source plan b hb σ'.mem r' rc (rc+4)) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hsw : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq => le_trans (by exact_mod_cast hq) hw
  have hrec' := hrec
  obtain ⟨hseg0, hdense0, hfra, hr3, hAt, hNat, hCap, hcut, hPack⟩ := hrec'
  obtain ⟨qw, mq, lq, hd9, hqwR, hdqw, hwd⟩ := h2q3g9_nat hNat
  obtain ⟨hS0, hF1, hFS, hFQ, hT, hLs, hW1, hW2⟩ := h2q3g9_nums C Q ps hrec
  have hnmS := h2q3g9_nmax_le C Q.F x.n (h2QSites x hp)
  have hm1 : mem (o.r₀+1) = o.ra := h2q3gk4_seg_get hseg0 (i := 1) (by simp)
  have hm2 : mem (o.r₀+2) = o.dsc := h2q3gk4_seg_get hseg0 (i := 2) (by simp)
  have hl1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live := by
    have := hdense0 1 (by norm_num) (by norm_num); simpa using this
  have hl2 : ((o.r₀+2 : ℕ) : ℤ) ∈ live := by
    have := hdense0 2 (by norm_num) (by norm_num); simpa using this
  have hraf : o.ra+6 ≤ o.fra := by
    obtain ⟨ctx, -, -, -, -, hrb, hbf, -⟩ := hAt; omega
  unfold h2q3gCells at hsp
  dsimp only at hsp
  set pl := h2q3gPlan C Q.F x.n (h2QSites x hp) with hpl
  have hd0 := hd
  unfold h2q3gDepth at hd
  have hdF : d+11+pl.F ≤ lim.depth := by omega
  have hRW : h2q3gRowWs (h2QSites x hp) pl.F = 4*(h2QSites x hp+1)*(pl.F+1)+64 := rfl
  have hPW : h2q3gPickWs pl.F = 4*(pl.F+1)+64 := rfl
  have hPlW : h2q3gPlanWs = 64 := rfl
  have hspace : o.fr₀+79 ≤ lim.space := by omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : State, σ0 = ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ := ⟨_, rfl⟩
  have e1 : σ0.loc 1 = o.r₀ := by simp [hσ0, frame]
  have e2 : σ0.loc 2 = o.fr₀ := by simp [hσ0, frame]
  have e0m : σ0.mem = mem := by simp [hσ0]
  rw [← hσ0]
  unfold h2q3g9Body
  refine IEnds.ngkSeq 100 _ (h2q3g9Rd1_run (σ := σ0) (r := live) (r₀ := o.r₀) (ra := o.ra)
    (dsc := o.dsc) (qw := qw) hS e1 (by rw [e0m]; exact hm1) hl1 (by rw [e0m]; exact hm2) hl2
    (by rw [e0m]; exact mq) lq (by simp only [max_lt_iff]; omega)) ?_
  rintro σ1 r1 ⟨f1, fm1, hr1, a3, a4, a5⟩
  have hr1' : live = r1 := hr1.symm
  subst hr1'
  have g1 : σ1.loc 1 = o.r₀ := by rw [f1 1 (by omega) (by omega) (by omega)]; exact e1
  have g2 : σ1.loc 2 = o.fr₀ := by rw [f1 2 (by omega) (by omega) (by omega)]; exact e2
  refine IEnds.ngkSeq (cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20) _
    (h2q3g9_plan_stage C Q ps cp A hPl hrec hS (by rw [fm1, e0m]) g1 g2 hd0 hspace hword) ?_
  rintro σ2 r2 ⟨fp, smp, hlp, hdenp, hsegp⟩
  obtain ⟨wd, hwdd⟩ : ∃ wd : ℕ → ℕ → ℕ, wd = fun z j =>
      if hz : z < h2QReqs x hp then h2q3gWord o.D o.e ⟨z, hz⟩ j else 0 := ⟨_, rfl⟩
  have hwd' : ∀ z : Fin (h2QReqs x hp), wd z.val = h2q3gWord o.D o.e z := by
    intro z; funext j; simp [hwdd, z.2]
  have h2' : σ2.loc 2 = o.fr₀ := by rw [fp 2 (by omega)]; exact g2
  have h3' : σ2.loc 3 = o.ra := by rw [fp 3 (by omega)]; exact a3
  have h4' : σ2.loc 4 = o.dsc := by rw [fp 4 (by omega)]; exact a4
  have h5' : σ2.loc 5 = qw := by rw [fp 5 (by omega)]; exact a5
  have hmm : ∀ y, y < o.fr₀ → σ2.mem y = mem y := fun y hy =>
    smp y ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hqw' : ∀ z < h2QReqs x hp, ∀ j < h2QSites x hp,
      σ2.mem (qw+z*h2QSites x hp+j) = (wd z j : ℤ) := by
    intro z hz j hj
    have := h2q3_idx_lt hz hj
    rw [hmm _ (by omega)]
    have := hwd ⟨z, hz⟩ j hj
    simpa [hwdd, hz] using this
  have hsegp' : Seg σ2.mem (o.fr₀+7) [(h2QSites x hp : ℤ),(h2QReqs x hp : ℤ),((2*mid x hp : ℕ) : ℤ),
      (x.n : ℤ),(pl.F : ℤ),(pl.T : ℤ),(pl.L : ℤ),(pl.nmax : ℤ)] := hsegp
  refine (h2q3g9_tail C cw ck cu A hRows hK hU wd hS h2' h3' h4' h5' hsegp' hdenp hF1 hT hLs hnmS
    (le_trans (by exact_mod_cast hW1) hword) (le_trans (by exact_mod_cast hW2) hword) (by omega)
    (hsw _ (by omega)) (hsw _ (by omega)) hdF (h2q3_dense_mono hlp hdqw) (by omega) hqw').mono (by omega) ?_
  rintro σ' r' hP
  have hP' := hP
  obtain ⟨l0, hb0, hs, hseg', hdh, hrow, hdr, hpick, hdp, hunit, hdu, m0, m1, m2, m3, hmem⟩ := hP
  have hbelow : ∀ y, y < o.fr₀ → σ'.mem y = mem y := fun y hy => by rw [hb0 y hy, hmm y hy]
  have hlive' : live ⊆ r' := hlp.trans hs
  refine ⟨o.fr₀+15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2), l0, by omega, (by unfold h2q3gCells; dsimp only; simp only [← hpl]; omega), m0,
    ?_, hbelow, h2q3g9_res C Q ps hrec wd hbelow hlive' hwd' hP'⟩
  simpa using hmem 0 (by norm_num)


end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomD9P` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: cost, the specification and the part

`h2q3g_p9_driver_done` (c = cp+cw+ck+cu+800).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_cost (cp cw ck cu PT RT PK UT R S : ℕ) :
    100+((cp*PT+20)+(200+(100+(200+(((cw*RT+20)+((R*(ck*PK+80)+20)+((cu*UT+20)+100)))))))) ≤
      (cp+cw+ck+cu+800)*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by
  have h1 : cp*PT ≤ cp*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : cw*RT ≤ cw*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : cu*UT ≤ cu*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : R*(ck*PK+80) ≤ ck*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) + 80*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by
    have e1 : R*(ck*PK) ≤ ck*((R+1)*(PK+1)) := by nlinarith [Nat.zero_le (ck*R), Nat.zero_le (ck*PK), Nat.zero_le ck, Nat.zero_le (ck*R*PK)]
    have e2 : R*80 ≤ 80*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := by omega
    have e3 : ck*((R+1)*(PK+1)) ≤ ck*(PT+RT+(R+1)*(PK+1)+UT+R+S+8+1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  nlinarith [Nat.zero_le (PT+RT+(R+1)*(PK+1)+UT+R+S+8+1)]

section

variable {P : Program}

theorem h2q3g9_spec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) (A : H2Q3GAddr)
    (hP : P[A.driver]? = some (h2q3g9Body A)) (hPl : H2Q3GPlanSpec C Q ps cp A P)
    (hRows : H2Q3GRowsSpec cw A P) (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P) :
    H2Q3GDriverSpec C Q ps (cp+cw+ck+cu+800) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hroom hword
  refine ⟨h2q3g9Body A, hP, ?_⟩
  have key := h2q3g9_key C Q ps cp cw ck cu A hPl hRows hK hU hRec hS hd hroom hword
  obtain ⟨σ', t, r', hexec, ht, rc, l0, h1, h2, h3, h4, h5, hres⟩ := key
  refine ⟨σ', t, r', rc, ht.trans ?_, hexec, l0, h1, h2, h3, h4, h5, hres⟩
  have hc := h2q3g9_cost cp cw ck cu (h2q3gPlanTime Q.F (h2QSites x hp) x.n)
    (h2q3gRowsTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2q3gPickTime (h2QSites x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2q3gUnitsTime (2*mid x hp) (h2q3gPlan C Q.F x.n (h2QSites x hp)).F
      (h2q3gPlan C Q.F x.n (h2QSites x hp)).L (h2q3gPlan C Q.F x.n (h2QSites x hp)).T)
    (h2QReqs x hp) (h2QSites x hp)
  unfold h2q3gWork
  dsimp only
  refine le_trans (le_of_eq ?_) (le_trans hc (le_of_eq ?_))
  · ring
  · ring

end

/-- The driver part. -/
def h2q3g9Part (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) :
    H2Q3GPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3GPlanSpec C Q ps cp A P ∧ H2Q3GRowsSpec cw A P ∧ H2Q3GPickSpec ck A P ∧
        H2Q3GUnitsSpec C cu A P)
      (H2Q3GDriverSpec C Q ps (cp+cw+ck+cu+800)) where
  lib A := [h2q3g9Body A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3g9Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    obtain ⟨n0, n1, n2, n3⟩ := hneed
    exact h2q3g9_spec C Q ps cp cw ck cu A hP n0 n1 n2 n3

/-- (G9, M) -/
theorem h2q3g_p9_driver_done : type_of% @h2q3g_p9_driver :=
  fun C Q ps cp cw ck cu => ⟨cp+cw+ck+cu+800, ⟨h2q3g9Part C Q ps cp cw ck cu⟩⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3g_p9_driver_done

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the pure rows of one class code

The rows of the code `code` of request `z`: the product of the per-unit item lists with the header
`[τ, code, tag]`. They are exactly the route descriptors of the request with that code.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section


theorem nikp_prod_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2Q3NProd [] (l :: ls) = l.flatMap fun it => (h2Q3NProd [] ls).map fun rest => it ++ rest := by
  simp [h2Q3NProd]

theorem nikp_prod_mem : ∀ (ls : List (List (List ℤ))) (kw : List ℤ),
    kw ∈ h2Q3NProd [] ls ↔ ∃ ws : List (List ℤ), List.Forall₂ (fun w l => w ∈ l) ws ls ∧
      kw = ws.flatten
  | [], kw => by
    simp [h2Q3NProd]
  | l :: ls, kw => by
    rw [nikp_prod_cons]
    simp only [List.mem_flatMap, List.mem_map, nikp_prod_mem ls]
    constructor
    · rintro ⟨it, hit, rest, ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨it :: ws, List.Forall₂.cons hit hws, by simp⟩
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | cons h1 h2 => exact ⟨_, h1, _, ⟨_, h2, rfl⟩, by simp⟩

theorem nikp_prod_nodup : ∀ ls : List (List (List ℤ)), (∀ l ∈ ls, l.Nodup) →
    (∀ l ∈ ls, ∀ it ∈ l, it.length = 2) → (h2Q3NProd [] ls).Nodup
  | [], _, _ => by simp [h2Q3NProd]
  | l :: ls, hn, hw => by
    rw [nikp_prod_cons, List.nodup_flatMap]
    have ih := nikp_prod_nodup ls (fun l' h => hn l' (by simp [h])) (fun l' h => hw l' (by simp [h]))
    refine ⟨fun it hit => ?_, ?_⟩
    · exact ih.map (fun a b h => List.append_cancel_left h)
    · have hl := hn l (by simp)
      refine hl.imp_of_mem (fun {a b} ha hb hab => ?_)
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro z hz hz'
      simp only [List.mem_map] at hz hz'
      obtain ⟨r1, -, rfl⟩ := hz
      obtain ⟨r2, -, h2⟩ := hz'
      have la := hw l (by simp) a ha
      have lb := hw l (by simp) b hb
      have := List.append_inj h2 (by omega)
      exact hab this.1.symm

theorem nikp_prod_mem_fin {F : ℕ} (items : Fin F → List (List ℤ)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kws : Fin F → List ℤ, (∀ f, kws f ∈ items f) ∧ kw = (List.finRange F).flatMap kws := by
  rw [nikp_prod_mem]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    have hlen : ws.length = F := by simpa using hws.length_eq
    refine ⟨fun f => ws[f.val]'(by omega), fun f => ?_, ?_⟩
    · have := List.forall₂_iff_get.1 hws
      obtain ⟨-, h⟩ := this
      have := h f.val (by omega) (by simp)
      simpa using this
    · have : (List.finRange F).map (fun f : Fin F => ws[f.val]'(by omega)) = ws := by
        apply List.ext_getElem <;> simp [hlen]
      rw [List.flatMap_def, this]
  · rintro ⟨kws, hk, rfl⟩
    refine ⟨List.ofFn kws, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 => ?_⟩
      simpa using hk ⟨i, by simpa using h1⟩
    · rw [List.ofFn_eq_map, List.flatMap_def]

/-- The route descriptors of request `z` with class code `code`. -/
def nikRteC {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (e : List ℤ) : Prop :=
  h2Q3NRte o z e ∧ e.getD 1 0 = (code : ℤ)

/-- The header of a code's rows. -/
def nikHdr {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) : List ℤ :=
  [((o.tau z).val : ℤ), (code : ℤ), ((o.D.request z : ℕ) : ℤ)]

/-- The rows of a code from the per-unit item lists. -/
def nikRows {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (code : ℕ) (items : Fin o.F → List (List ℤ)) : List (List ℤ) :=
  (h2Q3NProd [] (List.ofFn items)).map (nikHdr o z code ++ ·)

/-- The item list of unit `f` from the routed word list. -/
def nikItemsOf {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (c : (o.G.fam (o.tau z)).Cls) (f : Fin o.F)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) : List (List ℤ) :=
  match (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
  | none => []
  | some p => ls.map fun ω => [(p.val : ℤ), (h2Q3WordCode ω : ℤ)]

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

theorem nik_hdr_len (z : Fin (h2QReqs x hp)) (code : ℕ) : (nikHdr o z code).length = 3 := rfl

theorem nik_code_rte_lt (hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC) (z : Fin (h2QReqs x hp))
    (e : List ℤ) (h : h2Q3NRte o z e) : ∃ code < o.NC, e.getD 1 0 = (code : ℤ) := by
  obtain ⟨c, hv, p, ω, rfl, -⟩ := h
  refine ⟨h2Q3ClsCode _ c, lt_of_lt_of_le (h2q3s7c_clsCode_lt (o.G.fam (o.tau z)) c)
    (hNC _), ?_⟩
  simp [h2Q3NDescW]

theorem nik_descW_len (F tag τ code : ℕ) (pv ωv : Fin F → ℤ) :
    (h2Q3NDescW F tag τ code pv ωv).length = 3+2*F := by
  simp [h2Q3NDescW, List.length_flatMap]
  omega

theorem nik_rows_spec (z : Fin (h2QReqs x hp)) (c : (o.G.fam (o.tau z)).Cls)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor c)
    (ls : ∀ f : Fin o.F, List (Word ((o.G.fam (o.tau z)).U f).n))
    (hls : ∀ (f : Fin o.F) p,
      (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some p →
      (ls f).Nodup ∧ ∀ ω, ω ∈ ls f ↔ ω ∈ o.smp (o.tau z) c f p ∧
        (o.act (o.tau z) c f).RouteOK ((o.G.fam (o.tau z)).clsρ c f) p
          (o.G.qword (o.tau z) (o.D.query z) f) ω) :
    (nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f))).Nodup ∧
    (∀ e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)),
      e.length = 3+2*o.F) ∧
    ∀ e, e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)) ↔
      nikRteC o z (h2Q3ClsCode _ c) e := by
  classical
  have hmem : ∀ e, e ∈ nikRows o z (h2Q3ClsCode _ c) (fun f => nikItemsOf o z c f (ls f)) ↔
      ∃ kws : Fin o.F → List ℤ, (∀ f, kws f ∈ nikItemsOf o z c f (ls f)) ∧
        e = nikHdr o z (h2Q3ClsCode _ c) ++ (List.finRange o.F).flatMap kws := by
    intro e
    simp only [nikRows, List.mem_map, nikp_prod_mem_fin]
    constructor
    · rintro ⟨r, ⟨kws, hk, rfl⟩, rfl⟩; exact ⟨kws, hk, rfl⟩
    · rintro ⟨kws, hk, rfl⟩; exact ⟨_, ⟨kws, hk, rfl⟩, rfl⟩
  have hdescW : ∀ (pv ωv : Fin o.F → ℤ), h2Q3NDescW o.F (o.D.request z) (o.tau z).val
      (h2Q3ClsCode _ c) pv ωv = nikHdr o z (h2Q3ClsCode _ c) ++
        (List.finRange o.F).flatMap fun f => [pv f, ωv f] := fun pv ωv => rfl
  refine ⟨?_, ?_, ?_⟩
  · -- nodup
    unfold nikRows
    refine List.Nodup.map (fun a b h => List.append_cancel_left h) ?_
    refine nikp_prod_nodup _ ?_ ?_
    · intro l hl
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
      unfold nikItemsOf
      split
      · exact List.nodup_nil
      · rename_i p hp'
        exact (hls f p hp').1.map (fun a b h => by
          have : h2Q3WordCode a = h2Q3WordCode b := by simpa using congrArg (fun l => l.getD 1 0) h
          exact h2q3s2a_code_inj a b this)
    · intro l hl it hit
      obtain ⟨f, rfl⟩ := List.mem_ofFn.1 hl
      unfold nikItemsOf at hit
      split at hit
      · simp at hit
      · simp only [List.mem_map] at hit
        obtain ⟨ω, -, rfl⟩ := hit
        rfl
  · intro e he
    rw [hmem] at he
    obtain ⟨kws, hk, rfl⟩ := he
    have : ∀ f, (kws f).length = 2 := by
      intro f
      have := hk f
      unfold nikItemsOf at this
      split at this
      · simp at this
      · simp only [List.mem_map] at this
        obtain ⟨ω, -, h⟩ := this
        rw [← h]; rfl
    simp [nikHdr, List.length_flatMap, this]
    omega
  · intro e
    rw [hmem]
    constructor
    · rintro ⟨kws, hk, rfl⟩
      have hex : ∀ f, ∃ (p : (o.act (o.tau z) c f).Pre) (ω : Word ((o.G.fam (o.tau z)).U f).n),
          (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some p ∧
          ω ∈ ls f ∧ kws f = [(p.val : ℤ), (h2Q3WordCode ω : ℤ)] := by
        intro f
        have := hk f
        unfold nikItemsOf at this
        split at this
        · simp at this
        · rename_i p hp'
          simp only [List.mem_map] at this
          obtain ⟨ω, hω, h⟩ := this
          exact ⟨p, ω, hp', hω, h.symm⟩
      choose p ω hp' hω hk' using hex
      refine ⟨⟨c, hv, p, ω, ?_, fun f => ⟨hp' f, ((hls f (p f) (hp' f)).2 (ω f)).1 (hω f)⟩⟩, ?_⟩
      · rw [hdescW]
        congr 1
        exact List.flatMap_congr (fun f _ => hk' f)
      · simp [nikHdr]
    · rintro ⟨⟨c', hv', p, ω, he, hcond⟩, hcode⟩
      have hcc : h2Q3ClsCode _ c' = h2Q3ClsCode _ c := by
        rw [he] at hcode
        simp [h2Q3NDescW] at hcode
        exact_mod_cast hcode
      have hcc' : c' = c := by
        rw [← h2Q3S_clsOf_code_done _ c', hcc, h2Q3S_clsOf_code_done]
      subst hcc'
      refine ⟨fun f => [(p f).val, (h2Q3WordCode (ω f) : ℤ)], fun f => ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hcond f
        unfold nikItemsOf
        rw [h1]
        simp only [List.mem_map]
        exact ⟨ω f, ((hls f (p f) h1).2 (ω f)).2 ⟨h2, h3⟩, rfl⟩
      · rw [he, hdescW]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKAcc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the rows of all codes

The rows of the codes in increasing order are the route descriptors of the request, duplicate-free.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

/-- A descriptor of a code whose class is invalid does not exist. -/
theorem nik_rtec_invalid (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hinv : ¬ (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (e : List ℤ) : ¬ nikRteC o z code e := by
  rintro ⟨⟨c, hv, p, ω, he, -⟩, hcode⟩
  apply hinv
  have hcc : h2Q3ClsCode _ c = code := by
    rw [he] at hcode
    simp [h2Q3NDescW] at hcode
    exact_mod_cast hcode
  rw [← hcc, h2Q3S_clsOf_code_done]
  exact hv

/-- The class of a code below `NC` has that code. -/
theorem nik_code_cls (hNC : ∀ τ, (o.G.fam τ).nmax = o.nmax ∧ (o.G.fam τ).L = o.L)
    (hNC' : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hc : code < o.NC) :
    h2Q3ClsCode _ (h2Q3ClsOf (o.G.fam (o.tau z)) code) = code :=
  h2q3s7a_clsCode_clsOf _ _ (by rw [(hNC _).1, (hNC _).2, ← hNC']; exact hc)

theorem nik_rows_valid (hNC : ∀ τ, (o.G.fam τ).nmax = o.nmax ∧ (o.G.fam τ).L = o.L)
    (hNC' : o.NC = (o.nmax+1)^(o.F*(o.L+1))) (z : Fin (h2QReqs x hp)) (code : ℕ)
    (hc : code < o.NC)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (ls : ∀ f : Fin o.F, List (Word ((o.G.fam (o.tau z)).U f).n))
    (hls : ∀ (f : Fin o.F) p,
      (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
        (o.G.qword (o.tau z) (o.D.query z) f) = some p →
      (ls f).Nodup ∧ ∀ ω, ω ∈ ls f ↔
        ω ∈ o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p ∧
        (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).RouteOK
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) f) p
          (o.G.qword (o.tau z) (o.D.query z) f) ω) :
    (nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f))).Nodup ∧
    (∀ e ∈ nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f)),
      e.length = 3+2*o.F) ∧
    ∀ e, e ∈ nikRows o z code (fun f => nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f (ls f)) ↔
      nikRteC o z code e := by
  have := nik_rows_spec o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) hv ls hls
  rwa [nik_code_cls o hNC hNC' z code hc] at this

/-- The rows of the codes below `NC`, concatenated. -/
theorem nik_acc (hNC : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC) (z : Fin (h2QReqs x hp))
    (rows : ℕ → List (List ℤ)) (hn : ∀ code < o.NC, (rows code).Nodup)
    (hm : ∀ code < o.NC, ∀ e, e ∈ rows code ↔ nikRteC o z code e) :
    ((List.range o.NC).flatMap rows).Nodup ∧
    (∀ e, e ∈ (List.range o.NC).flatMap rows ↔ h2Q3NRte o z e) ∧
    ((List.range o.NC).flatMap rows).length = h2Q3NRCnt o z := by
  have hnd : ((List.range o.NC).flatMap rows).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun code hc => hn code (List.mem_range.1 hc), ?_⟩
    refine (List.nodup_range).imp_of_mem (fun {a b} ha hb hab => ?_)
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro e h1 h2
    have h1' := (hm a (List.mem_range.1 ha) e).1 h1
    have h2' := (hm b (List.mem_range.1 hb) e).1 h2
    exact hab (by have := h1'.2.symm.trans h2'.2; exact_mod_cast this)
  have hmem : ∀ e, e ∈ (List.range o.NC).flatMap rows ↔ h2Q3NRte o z e := by
    intro e
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨code, hc, he⟩
      exact ((hm code (List.mem_range.1 hc) e).1 he).1
    · intro h
      obtain ⟨code, hc, hcode⟩ := nik_code_rte_lt o hNC z e h
      exact ⟨code, List.mem_range.2 hc, (hm code hc e).2 ⟨h, hcode⟩⟩
  refine ⟨hnd, hmem, ?_⟩
  classical
  have hset : {e | h2Q3NRte o z e} = ↑((List.range o.NC).flatMap rows).toFinset := by
    ext e; simp [hmem]
  unfold h2Q3NRCnt
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRLay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the workspace layout of `icode`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The addresses of the workspace of one request, from `ws` (digits `dg = ws`). -/
structure NikLay (F L S P5 ws : ℕ) where
  uA : ℕ
  scA : ℕ
  qbA : ℕ
  mkA : ℕ
  ibA : ℕ
  capA : ℕ
  tabA : ℕ
  hdrA : ℕ
  hu : uA = ws + F*(L+1)
  hsc : scA = uA + L*3 + 14
  hqb : qbA = scA + S + L + 8
  hmk : mkA = qbA + S*F*2
  hib : ibA = mkA + P5
  hcap : capA = (P5 + P5*P5)*2
  htab : tabA = ibA + F*capA
  hhdr : hdrA = tabA + F*2

/-- The layout of the workspace as a function. -/
def nikLayOf (F L S P5 ws : ℕ) : NikLay F L S P5 ws where
  uA := ws + F*(L+1)
  scA := ws + F*(L+1) + L*3 + 14
  qbA := ws + F*(L+1) + L*3 + 14 + S + L + 8
  mkA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2
  ibA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5
  capA := (P5 + P5*P5)*2
  tabA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5 + F*((P5 + P5*P5)*2)
  hdrA := ws + F*(L+1) + L*3 + 14 + S + L + 8 + S*F*2 + P5 + F*((P5 + P5*P5)*2) + F*2
  hu := rfl
  hsc := rfl
  hqb := rfl
  hmk := rfl
  hib := rfl
  hcap := rfl
  htab := rfl
  hhdr := rfl

/-- The layout fits the workspace. -/
theorem NikLay.fits {F L S P5 ws : ℕ} (A : NikLay F L S P5 ws) (hP5 : P5 = 5^S) :
    A.hdrA + 3 ≤ ws + (F*(L+1)+(11+3*(L+1))+(S+L+8)+F*(2*S)+F*(2*(5^S+25^S))+5^S+2*F+16) := by
  have h25 : (25:ℕ)^S = P5*P5 := by rw [hP5, ← mul_pow]; norm_num
  rw [A.hhdr, A.htab, A.hib, A.hmk, A.hqb, A.hsc, A.hu, A.hcap, h25, ← hP5]
  have e1 : S*F*2 = F*(2*S) := by ring
  have e2 : F*((P5 + P5*P5)*2) = F*(2*(P5+P5*P5)) := by ring
  rw [e1, e2]
  omega

/-- The workspace of a unit's query data lies between `sc` and `mk`. -/
theorem NikLay.qa_le {F L S P5 ws f : ℕ} (A : NikLay F L S P5 ws) (hf : f < F) :
    A.qbA + f*(S*2) + S*2 ≤ A.mkA := by
  have : (f+1)*(S*2) ≤ F*(S*2) := Nat.mul_le_mul_right _ hf
  have e : S*F*2 = F*(S*2) := by ring
  have e' : (f+1)*(S*2) = f*(S*2)+S*2 := by ring
  have h1 := A.hmk
  omega

/-- The item list of unit `f`. -/
theorem NikLay.ib_le {F L S P5 ws f : ℕ} (A : NikLay F L S P5 ws) (hf : f < F) :
    A.ibA + f*A.capA + A.capA ≤ A.tabA := by
  have : (f+1)*A.capA ≤ F*A.capA := Nat.mul_le_mul_right _ hf
  have e' : (f+1)*A.capA = f*A.capA+A.capA := by ring
  have h1 := A.htab
  omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the standing hypotheses and their numeric facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `ireq`, as one bundle (memory `mem0`, live set `live0`). -/
structure NikB (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out : ℕ) : Prop where
  env : H2Q3NEnv C Q Nb M ε ps lim o mem0 live0
  glob : H2Q3SGlobAt C o.G o.sel o.NC mem0 live0 g (g+(10+o.T*o.F))
  hfr : o.fr₀ ≤ g
  hws : g+(10+o.T*o.F) ≤ ws
  hout : ws+h2Q3NIWs o ≤ out
  hsp : out ≤ lim.space
  hstd : Std lim
  hw1 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word
  hw2 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

/-- Numeric facts of a record. -/
structure NikNum {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) : Prop where
  hF0 : 0 < o.F
  hFS : o.F ≤ h2QSites x hp
  hT0 : 0 < o.T
  hLn : ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax
  hsum : ∀ τ, ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp
  hnS : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp
  hNCd : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC
  hNCe : o.NC = (o.nmax+1)^(o.F*(o.L+1))
  hSG : ∀ τ c f p, (o.smp τ c f p).length ≤
    5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n
  hNC1 : o.NC ≤ x.n+h2QSites x hp+1

theorem nik_num {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) : NikNum o := by
  obtain ⟨hF, hFS, hT, hL, -, hNC1, -, hnS⟩ := h2q3nik_atoms o h
  obtain ⟨-, -, -, hsum, hLn⟩ := h2q3nsm_base_facts o h
  obtain ⟨-, -, -, -, r5, -, -, r8, r9⟩ := h
  obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := r5
  exact ⟨hF, hFS, hT, hLn, hsum, hnS, p4, r9, r8.2.1, hNC1⟩

/-- The standing facts persist when memory changes only above `fr₀`. -/
theorem NikB.frame {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
    {z : Fin (h2QReqs x hp)} {mem0 mem : ℕ → ℤ} {live0 live : Set ℤ} {g ws out : ℕ}
    (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out)
    (hSame : ∀ y < ws, mem y = mem0 y) (hLive : live0 ⊆ live) :
    NikB C Q Nb M ε ps lim o z mem live g ws out := by
  obtain ⟨⟨hn, source, plan, b, hb, hRec⟩, hg, h1, h2, h3, h4, h5, h6, h7⟩ := hB
  refine ⟨⟨hn, source, plan, b, hb, h2q3ngk_rec_frame o hRec (fun y hy => hSame y (by omega)) hLive⟩,
    h2q3s7c_globAt_frame C hg (fun y hy => hSame y (by omega)) hLive le_rfl, h1, h2, h3, h4, h5, h6, h7⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRSm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): register-state combinators

Straight-line call-free segments (`smIEnds`), calls with a relational postcondition, tests, and
a signed load, all on `SlSt` states (registers are naturals).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- A call-free segment. -/
theorem nikSeg (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) (r0 : Set ℤ) (hr : s.r ⊆ r0)
    (h : smOk nikE0 lim P d B l s) :
    IEnds lim P d (smStmt l) s.σ r0 (smCost nikE0 l s) fun σ' r' =>
      σ' = (smRun nikE0 l s).σ ∧ (smRun nikE0 l s).r ⊆ r' :=
  smIEnds nikE0 hB l s r0 hr h

/-- The state after a call, as a register state. -/
def nikAfter (s : SlSt) (x : ℕ) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : SlSt :=
  ⟨Function.update s.ρ x ret.toNat, μ', r'⟩

theorem nikAfter_σ (s : SlSt) (x : ℕ) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) (h : 0 ≤ ret) :
    (⟨Function.update s.σ.loc x ret, μ'⟩ : State) = (nikAfter s x ret μ' r').σ := by
  have : ret = ((ret.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg h).symm
  simp only [nikAfter, SlSt.σ, State.mk.injEq, and_true]
  conv_lhs => rw [this]
  exact update_σ_loc s x _

/-- A call, with its result in register `x`. -/
theorem nikCallS (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) (Tc : ℕ)
    (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update s.σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) s.σ r Tc Q := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  refine IEnds.call (args := args) (vals := args.map fun e => (slEv s.ρ e : ℤ)) hp
    (fun e he => (slEsr (r := r) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := r) hσ hB e (hargs e he)).2.2) hd hT h
  refine List.map_congr_left fun e he => ?_
  exact (slEsr (r := r) hσ hB e (hargs e he)).2.1


/-- A call whose result is junk: the register is reset to `0` at once. -/
theorem nikCallZ (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s₂ : Stmt}
    {Q : State → Set ℤ → Prop}
    (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) (Tc Tr : ℕ)
    (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc) (hB1 : 1 ≤ B)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s₂ (nikAfter s x 0 μ' r').σ r' Tr Q) :
    IEnds lim P d (.call p args x ;; (.set x (k 0) ;; s₂)) s.σ r (Tc+(2+Tr)) Q := by
  refine IEnds.seq Tc (nikCallS hB hr hargs hd Tc hp hT (Q := fun σ' r' =>
    ∃ ret μ'', R ret μ'' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ''⟩) (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ (by omega)
  rintro σ' r' ⟨ret, μ', hR, rfl⟩
  have hB1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB1) hB
  refine IEnds.seq 2 (IEnds.set (Q := fun σ'' r'' => σ'' = (nikAfter s x 0 μ' r').σ ∧ r'' = r')
      (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost])
      (by
        refine ⟨?_, rfl⟩
        simp only [nikAfter, SlSt.σ, State.mk.injEq, and_true, Expr.val, Function.update_idem]
        funext y; by_cases hy : y = x <;> simp [Function.update_apply, hy])) ?_ (by omega)
  rintro σ'' r'' ⟨rfl, rfl⟩
  exact (h ret μ' r'' hR).mono (by omega) (fun _ _ h => h)

/-- A test on registers. -/
theorem nikIteS (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (c : Cn) (hc : c.ok s.ρ B)
    {s₁ s₂ : Stmt} {T₁ T₂ T : ℕ} {Q : State → Set ℤ → Prop}
    (h₁ : c.b s.ρ = true → IEnds lim P d s₁ s.σ r T₁ Q)
    (h₂ : c.b s.ρ = false → IEnds lim P d s₂ s.σ r T₂ Q) (hT : c.cost+1+max T₁ T₂ ≤ T) :
    IEnds lim P d (.ite c.cond s₁ s₂) s.σ r T Q := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  obtain ⟨hs, hrd, hh⟩ := Cn.iends_ite (r := r) c hB hσ hc
  refine IEnds.ite hs hrd (fun ht => ?_) (fun ht => ?_) (by rw [Cn.cond_cost]; omega)
  · refine (h₁ (hh.mp ht)).mono ?_ (fun _ _ h => h)
    rw [Cn.cond_cost]; omega
  · have : c.b s.ρ = false := by
      cases hb : c.b s.ρ
      · rfl
      · exact absurd (hh.mpr hb) ht
    refine (h₂ this).mono ?_ (fun _ _ h => h)
    rw [Cn.cond_cost]; omega

/-- A signed load `x := M[a]+1` (a natural, `0` for the value `-1`). -/
theorem nikLdP (hB : (B : ℤ) ≤ lim.word) (x : ℕ) (a : Expr) (s : SlSt) (r0 : Set ℤ)
    (hr : s.r ⊆ r0) (ha : slRok s.ρ B a) (hlt : slEv s.ρ a < lim.space)
    (hmem : ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r) (hge : -1 ≤ s.μ (slEv s.ρ a))
    (hle : s.μ (slEv s.ρ a) + 1 ≤ B) (hB1 : 1 ≤ B) :
    IEnds lim P d (.set x (M a +' k 1)) s.σ r0 (a.cost+4) fun σ' r' =>
      σ' = (⟨Function.update s.ρ x (s.μ (slEv s.ρ a) + 1).toNat, s.μ, s.r⟩ : SlSt).σ ∧ s.r ⊆ r' := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  have hw : (B : ℤ) ≤ lim.word := hB
  have hae := slEsr (r := r0) hσ hB a ha
  have hv : (M a +' k 1).val s.σ = s.μ (slEv s.ρ a) + 1 := by
    simp only [Expr.val, Op.eval, hae.2.1, Int.toNat_natCast]; rfl
  have hB1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB1) hB
  have hsafe : (M a +' k 1).Safe lim s.σ := by
    refine ⟨⟨hae.1, ?_⟩, ?_, ?_⟩
    · rw [hae.2.1]; exact ⟨by positivity, by exact_mod_cast hlt⟩
    · simpa [Expr.Safe] using hB1'
    · have : (Op.add).eval ((M a).val s.σ) ((k 1).val s.σ) = s.μ (slEv s.ρ a) + 1 := hv
      rw [this, abs_le]; constructor <;> omega
  refine IEnds.set hsafe ⟨⟨hae.2.2, ?_⟩, trivial⟩ (by simp [Expr.cost]) ?_
  · rw [hae.2.1]; exact hr hmem
  · refine ⟨?_, hr⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    have hv' : Expr.val ⟨fun x => (s.ρ x : ℤ), s.μ⟩ (M a +' k 1) = s.μ (slEv s.ρ a) + 1 := hv
    rw [hv']
    funext y
    by_cases hy : y = x
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRProg` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the programs

`icode(r0, g, z, ws, out, code, τ, tag, S, P5)` writes the rows of one class code at `out` and
returns their number; `ireq(r0, g, z, ws, out)` hoists `qunit`, loops over the codes and sums.

`icode` registers: `0 r0 / result`, `1 g`, `2 z`, `3 ws = dg`, `4 out`, `5 code`, `6 τ`, `7 tag`,
`8 S`, `9 P5`, `10 F`, `11 L`, `12 smpT`, `13 pre`, `14 NC`, `15 u`, `16 sc`, `17 qb`, `18 mk`,
`19 ib`, `20 cap`, `21 tab`, `22 hdr`, `23, 24` call results, `25 f`, `26 .. 36` unit temporaries.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The reads and the layout of `icode`. -/
def nikIPre : List Sm :=
  [.ld 10 (v 1 +' k 1), .ld 11 (v 1 +' k 2), .ld 12 (v 0 +' k 6), .ld 13 (v 0 +' k 4),
   .ld 14 (v 1 +' k 4), .set 15 (v 3 +' v 10 *' (v 11 +' k 1)),
   .set 16 (v 15 +' v 11 *' k 3 +' k 14), .set 17 (v 16 +' v 8 +' v 11 +' k 8),
   .set 18 (v 17 +' v 8 *' v 10 *' k 2), .set 19 (v 18 +' v 9),
   .set 20 ((v 9 +' v 9 *' v 9) *' k 2), .set 21 (v 19 +' v 10 *' v 20),
   .set 22 (v 21 +' v 10 *' k 2), .st (v 22) (v 6), .st (v 22 +' k 1) (v 5),
   .st (v 22 +' k 2) (v 7)]

/-- The unit-loop body. -/
def nikUPre : List Sm := [.ld 27 (v 15 +' k 3), .set 29 (v 21 +' v 25 *' k 2)]

def nikUNone : List Sm := [.st (v 29) (k 0), .st (v 29 +' k 1) (k 0)]

def nikUFound1 : List Sm :=
  [.set 28 (v 28 -' k 1), .ld 30 (v 12 +' (v 6 *' v 14 +' v 5) *' v 10 +' v 25),
   .set 31 (v 30 +' v 28 *' k 2), .ld 32 (v 31), .ld 33 (v 31 +' k 1),
   .set 34 (v 17 +' v 25 *' v 8 *' k 2), .set 35 (v 19 +' v 25 *' v 20)]

def nikUFound2 : List Sm := [.st (v 29) (v 35), .st (v 29 +' k 1) (v 36)]

/-- The pre-table read `p+1`. -/
def nikUP : Stmt := .set 28 (M (v 13 +' (v 2 *' v 10 +' v 25) *' (v 11 +' k 1) +' v 27) +' k 1)

def nikUBody (cx ir : ℕ) : Stmt :=
  .call cx [v 1, v 6, v 5, v 25, v 15, v 16, v 3] 26 ;; .set 26 (k 0) ;; smStmt nikUPre ;; nikUP ;;
  .ite (Cn.eq (v 28) (k 0)).cond (smStmt nikUNone)
    (smStmt nikUFound1 ;; .call ir [v 15, v 34, v 32, v 33, v 28, v 18, v 35] 36 ;;
      smStmt nikUFound2)

/-- `icode`. -/
def nikIcode (cd va cx ir pr : ℕ) : Stmt :=
  smStmt nikIPre ;; .call cd [v 1, v 6, v 5, v 3] 23 ;; .set 23 (k 0) ;; .call va [v 1, v 6, v 5, v 3] 24 ;;
  .ite (Cn.eq (v 24) (k 1)).cond
    (.for 25 (v 10) (nikUBody cx ir) ;; .call pr [v 10, v 21, v 22, k 3, k 2, v 4] 0)
    (.set 0 (k 0))

/-- `ireq`. -/
def nikIreqPre : List Sm :=
  [.ld 5 (v 0 +' k 1), .ld 6 (v 5 +' k 2), .ld 7 (v 5 +' k 3), .ld 8 (v 7 +' k 5),
   .ld 9 (v 8 +' v 2), .ld 10 (v 6 +' k 5), .ld 11 (v 10 +' v 2), .ld 12 (v 6),
   .ld 13 (v 1 +' k 1), .ld 14 (v 1 +' k 2), .ld 15 (v 1 +' k 4)]

def nikIreqLay : List Sm :=
  [.set 17 (v 3 +' v 13 *' (v 14 +' k 1) +' v 14 *' k 3 +' k 14 +' v 12 +' v 14 +' k 8),
   .set 20 (k 0), .set 21 (v 4)]

def nikIreqStep : List Sm :=
  [.set 21 (v 21 +' v 19 *' (v 13 *' k 2 +' k 3)), .set 20 (v 20 +' v 19)]

def nikIreq (qu ic pw : ℕ) : Stmt :=
  smStmt nikIreqPre ;; .call pw [v 12] 16 ;; smStmt nikIreqLay ;;
  .for 18 (v 13) (.call qu [v 0, v 2, v 18, v 17 +' v 18 *' v 12 *' k 2] 19 ;; .set 19 (k 0)) ;;
  .for 22 (v 15) (.call ic [v 0, v 1, v 2, v 3, v 21, v 22, v 9, v 11, v 12, v 16] 19 ;;
    smStmt nikIreqStep) ;;
  smStmt [.set 0 (v 20)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRUI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the unit-loop invariant of `icode`

After `j` units of the code `code` of request `z`: the registers of the prelude, memory unchanged
outside the workspace, the header, the digits, the unit query data, and the item lists of units
`< j` with their table entries.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

/-- The registers of `icode` after the prelude. -/
def NikIReg (s : SlSt) : Prop :=
  s.ρ 1 = g ∧ s.ρ 2 = z.val ∧ s.ρ 3 = ws ∧ s.ρ 4 = out ∧ s.ρ 5 = code ∧ s.ρ 6 = (o.tau z).val ∧
  s.ρ 7 = o.D.request z ∧ s.ρ 8 = h2QSites x hp ∧ s.ρ 9 = 5^(h2QSites x hp) ∧ s.ρ 10 = o.F ∧
  s.ρ 11 = o.L ∧ s.ρ 12 = smpA ∧ s.ρ 13 = preA ∧ s.ρ 14 = o.NC ∧ s.ρ 15 = lay.uA ∧
  s.ρ 16 = lay.scA ∧ s.ρ 17 = lay.qbA ∧ s.ρ 18 = lay.mkA ∧ s.ρ 19 = lay.ibA ∧
  s.ρ 20 = lay.capA ∧ s.ρ 21 = lay.tabA ∧ s.ρ 22 = lay.hdrA

/-- The digits of the class code at `dg = ws`, as `cdig` writes them. -/
def NikDig (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ (f : Fin o.F) (e : Fin ((o.G.fam (o.tau z)).L+1)),
    μ (ws+f.val*((o.G.fam (o.tau z)).L+1)+e.val) =
      ((h2Q3ClsOf (o.G.fam (o.tau z)) code f e : ℕ) : ℤ)) ∧
  H2Q3SIn r 0 (ws+o.F*((o.G.fam (o.tau z)).L+1)) ws (o.F*((o.G.fam (o.tau z)).L+1))

/-- The item table entry of unit `f`: a pointer and the items of `ls`. -/
def NikTabF (f : Fin o.F) (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) (μ : ℕ → ℤ)
    (r : Set ℤ) : Prop :=
  ∃ ptr : ℕ,
    Seg μ (lay.tabA+2*f.val) [(ptr : ℤ), ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length : ℤ)] ∧
    Seg μ ptr (nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).flatten ∧
    oracleLightDenseSpan r ((lay.tabA+2*f.val : ℕ) : ℤ) 2 ∧
    oracleLightDenseSpan r (ptr : ℤ) (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length*2 : ℕ) : ℤ) ∧
    (ptr+(nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length*2 ≤
          lay.ibA+f.val*lay.capA+lay.capA ∧
      ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) f ls).length = 0 ∨
        lay.ibA+f.val*lay.capA ≤ ptr))

/-- The list of the routed words of unit `f` is the one the spec of `iroute` describes. -/
def NikLsOk (f : Fin o.F) (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) : Prop :=
  ∀ p, (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) = some p →
    ls.Nodup ∧ ∀ ω, ω ∈ ls ↔ ω ∈ o.smp (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f p ∧
      (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) f).RouteOK
        ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) f) p
        (o.G.qword (o.tau z) (o.D.query z) f) ω

/-- The unit-loop invariant. -/
def NikUI (j : ℕ) (s : SlSt) : Prop :=
  NikIReg o z g ws out code smpA preA lay s ∧
  (∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → s.μ y = mem0 y) ∧ live0 ⊆ s.r ∧
  Seg s.μ lay.hdrA [((o.tau z).val : ℤ), (code : ℤ), ((o.D.request z : ℕ) : ℤ)] ∧
  oracleLightDenseSpan s.r (lay.hdrA : ℤ) 3 ∧
  NikDig o z ws code s.μ s.r ∧
  (∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) s.μ s.r
    (lay.qbA+f.val*(h2QSites x hp*2)) (lay.qbA+f.val*(h2QSites x hp*2)+2*h2QSites x hp)) ∧
  (∀ f : Fin o.F, f.val < j → ∃ ls, NikLsOk o z code f ls ∧ NikTabF o z ws code lay f ls s.μ s.r)

/-- The cells the invariant after `j` units depends on: they are never written by a unit step. -/
def NikProt (j y : ℕ) : Prop :=
  (ws ≤ y ∧ y < lay.uA) ∨ (lay.qbA ≤ y ∧ y < lay.mkA) ∨ (lay.ibA ≤ y ∧ y < lay.ibA+j*lay.capA) ∨
    (lay.tabA ≤ y ∧ y < lay.tabA+2*j) ∨ (lay.hdrA ≤ y ∧ y < lay.hdrA+3)

theorem nik_items_len2 (f : Fin o.F) (c : (o.G.fam (o.tau z)).Cls)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) :
    ∀ it ∈ nikItemsOf o z c f ls, it.length = 2 := by
  intro it hit
  unfold nikItemsOf at hit
  split at hit
  · simp at hit
  · simp only [List.mem_map] at hit
    obtain ⟨ω, -, rfl⟩ := hit
    rfl

theorem nik_flat_len (f : Fin o.F) (c : (o.G.fam (o.tau z)).Cls)
    (ls : List (Word ((o.G.fam (o.tau z)).U f).n)) :
    (nikItemsOf o z c f ls).flatten.length = (nikItemsOf o z c f ls).length*2 := by
  have h := nik_items_len2 o z f c ls
  rw [List.length_flatten]
  generalize nikItemsOf o z c f ls = il at h ⊢
  induction il with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h a (by simp), ih (fun it hit => h it (by simp [hit]))]
    ring

theorem nik_qa_frame {U : UnitSpec} {q : Word U.n} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {qa qtop : ℕ}
    (h : H2Q3NQAt U q μ r qa qtop) (hμ : ∀ y, qa ≤ y → y < qa+2*U.n → μ' y = μ y)
    (hr : r ⊆ r') : H2Q3NQAt U q μ' r' qa qtop := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2q3s7c_in_mono h1 hr le_rfl, fun j => ?_, fun j d => ?_⟩
  · rw [hμ _ (by omega) (by have := j.isLt; omega)]; exact h2 j
  · rw [hμ _ (by omega) (by have := j.isLt; omega)]; exact h3 j d

theorem NikUI.congr {j : ℕ} {s s' : SlSt} (hN : NikNum o)
    (h : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (hμ : ∀ y, NikProt o ws lay j y → s'.μ y = s.μ y) (hr : s.r ⊆ s'.r)
    (hρ : NikIReg o z g ws out code smpA preA lay s')
    (hout : ∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → s'.μ y = mem0 y) :
    NikUI o z mem0 live0 g ws out code smpA preA lay j s' := by
  obtain ⟨hreg, hout0, hlive, hseg, hspan, ⟨hdig, hdigIn⟩, hqa, htab⟩ := h
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  refine ⟨hρ, hout, hlive.trans hr, ?_, h2q3_dense_mono hr hspan, ⟨?_, h2q3s7c_in_mono hdigIn hr le_rfl⟩, ?_, ?_⟩
  · refine hseg.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
    · have := lay.hhdr; omega
    · simp at hi; omega
  · intro f e
    rw [hμ _ (Or.inl ⟨by omega, ?_⟩)]
    · exact hdig f e
    · have := lay.hu
      have h1 : f.val*((o.G.fam (o.tau z)).L+1)+e.val < o.F*((o.G.fam (o.tau z)).L+1) :=
        h2q3_idx_lt f.isLt e.isLt
      have h2 : o.F*(o.L+1) = o.F*((o.G.fam (o.tau z)).L+1) := by rw [hL]
      omega
  · intro f
    refine nik_qa_frame (hqa f) (fun y hy1 hy2 => hμ _ (Or.inr (Or.inl ⟨?_, ?_⟩))) hr
    · omega
    · have := hN.hnS (o.tau z) f
      have h3 := lay.hmk
      have h4 : (f.val+1)*(h2QSites x hp*2) ≤ o.F*(h2QSites x hp*2) := Nat.mul_le_mul_right _ f.isLt
      have e1 : (f.val+1)*(h2QSites x hp*2) = f.val*(h2QSites x hp*2)+h2QSites x hp*2 := by ring
      have e2 : h2QSites x hp*o.F*2 = o.F*(h2QSites x hp*2) := by ring
      omega
  · intro f hf
    obtain ⟨ls, hls, ptr, t1, t2, t3, t4, t5⟩ := htab f hf
    refine ⟨ls, hls, ptr, ?_, ?_, h2q3_dense_mono hr t3, h2q3_dense_mono hr t4, t5⟩
    · refine t1.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))
      · simp at hi; omega
      · simp at hi
        have hfj : (f.val+1)*2 ≤ j*2 := Nat.mul_le_mul_right _ hf
        nlinarith
    · have hlen := nik_flat_len o z f (h2Q3ClsOf (o.G.fam (o.tau z)) code) ls
      have hfj : (f.val+1)*lay.capA ≤ j*lay.capA := Nat.mul_le_mul_right _ hf
      have e1 : (f.val+1)*lay.capA = f.val*lay.capA+lay.capA := by ring
      refine t2.congr fun i hi => hμ _ (Or.inr (Or.inr (Or.inl ?_)))
      rw [hlen] at hi
      obtain ⟨h2, h0 | h1⟩ := t5
      · omega
      · constructor <;> omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKRStep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): one unit of `icode` — table facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The record words `pre` and `smpT`, the shell/prefix table and the samples table, below `fr₀`. -/
theorem NikB.rec_parts (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) :
    (mem0 (o.r₀+4) = (o.pre : ℤ) ∧ (((o.r₀+4 : ℕ) : ℤ) ∈ live0)) ∧
    (mem0 (o.r₀+6) = (o.smpT : ℤ) ∧ (((o.r₀+6 : ℕ) : ℤ) ∈ live0)) ∧
    H2Q3OShellAt o.G o.L o.nmax mem0 live0 o.sh o.pre o.r₀ ∧
    H2Q3OSmpAt C o.G o.sel o.smp mem0 live0 o.NC o.smpT o.r₀ ∧ o.r₀+7 ≤ o.fr₀ := by
  obtain ⟨⟨hn, source, plan, b, hb, hRec⟩, -⟩ := hB
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hRec
  have hs := fun i (hi : i < 7) => r1 i hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, r4.2.2.2.2, r7, r3⟩
  · simpa using r1 4 (by simp)
  · simpa using r2 4 (by norm_num) (by norm_num)
  · simpa using r1 6 (by simp)
  · simpa using r2 6 (by norm_num) (by norm_num)

/-- The pre-table value of a query is the prefix index or `-1`. -/
theorem nik_prefix_val (U : UnitSpec) (A : UnitAct U) (q : Word U.n) :
    h2Q3Prefix U A.j q = match A.prefixIdx q with | none => -1 | some p => (p.val : ℤ) := by
  unfold h2Q3Prefix UnitAct.prefixIdx
  cases U.fullPath q with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    cases (U.catalog A.j).finIdxOf? (histTrunc U.L A.j p) <;> rfl

theorem nik_sumW_arith (S F n : ℕ) (h : F ≤ S) : S+F ≤ (n+S+2)^2 := by
  have h1 : S+F ≤ 2*S := by omega
  have h2 : 2*S ≤ (S+2)^2 := by nlinarith
  have h3 : (S+2)^2 ≤ (n+S+2)^2 := Nat.pow_le_pow_left (by omega) 2
  omega

theorem nik_iws_ge {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    o.F*(o.L+1) + h2Q3SCtxW o.L + (h2QSites x hp+o.L+8) ≤ h2Q3NIWs o := by
  unfold h2Q3NIWs
  have h1 := Nat.zero_le (o.F*(2*h2QSites x hp))
  have h2 := Nat.zero_le (o.F*(2*(5^h2QSites x hp+25^h2QSites x hp)))
  have h3 := Nat.zero_le (5^h2QSites x hp)
  omega

/-- The effect of the `ctx` call on the invariant. -/
theorem nik_u_ctx {c7a : ℕ} {A : H2Q3SAddr} {P : Program} (hCls : H2Q3SClassSpec C c7a A P)
    (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {code smpA preA : ℕ} (hcode : code < o.NC)
    (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam (o.tau z)) code))
    (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {d j : ℕ} (hd : d+4 ≤ lim.depth)
    (hj : j < o.F) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r)
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) :
    IMeets lim P A.ctx d [(g : ℤ), (((o.tau z).val : ℕ) : ℤ), (code : ℤ), (j : ℤ), (lay.uA : ℤ),
      (lay.scA : ℤ), (ws : ℤ)] s.μ r
      (c7a*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
        ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2)^3))
      (fun ret μ' r' =>
        SameOn (fun y => (y < lay.uA ∨ lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L ≤ y) ∧
          (y < lay.scA ∨ lay.scA+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
            ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+8) ≤ y)) s.μ μ' ∧ r ⊆ r' ∧
        H2Q3SCtxAt ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩) μ' r' lay.uA
          (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L) ∧
        H2Q3SBnd ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)
          ((o.G.fam (o.tau z)).clsρ (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩)) := by
  obtain ⟨hreg, hout0, hlive, hhdr, hhsp, ⟨hdig, hdigIn⟩, hqa, htab⟩ := hs
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hfit := lay.fits rfl
  have hIWs : h2Q3NIWs o = o.F*(o.L+1)+(h2Q3SCtxW o.L)+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
      o.F*(2*(5^h2QSites x hp+5^h2QSites x hp*5^h2QSites x hp))+5^h2QSites x hp+2*o.F+16 := by
    unfold h2Q3NIWs
    have : (25:ℕ)^h2QSites x hp = 5^h2QSites x hp*5^h2QSites x hp := by rw [← mul_pow]; norm_num
    rw [this]
  have hctxW : h2Q3SCtxW o.L = 11+3*(o.L+1) := rfl
  have hspace := hB.hout
  have hge := nik_iws_ge o
  have hsp := hB.hsp
  have hsd : ws+h2Q3NIWs o ≤ lim.space := by omega
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have htab' := lay.htab
  have hhdr' := lay.hhdr
  have hglob : H2Q3SGlobAt C o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1)) := by
    refine h2q3s7c_globAt_frame C hB.glob (fun y hy => hout0 y (Or.inl (by have := hB.hws; omega)))
      (hlive.trans hr) ?_
    have := hB.hws; rw [hL]; omega
  have hwU : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word := by
    rw [hL]
    refine le_trans ?_ hB.hw1
    exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)
  have hwO : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word := by
    rw [hL]; exact hB.hw1
  have hsumW : ((∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hB.hw2
    have h1 : ∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) = h2QSites x hp+o.F := by
      rw [Finset.sum_add_distrib, hN.hsum]; simp
    rw [h1]
    have := hN.hFS
    exact_mod_cast nik_sumW_arith _ _ _ this
  have hctx := hCls lim d o.D o.hc o.G o.sel o.NC s.μ r g (ws+o.F*((o.G.fam (o.tau z)).L+1))
    (o.tau z) code ws hglob (by rw [hL]; omega) hcode hdig (h2q3s7c_in_mono hdigIn hr le_rfl)
    hB.hstd hd hwU hwO (hN.hnS (o.tau z)) hsumW
  have hUL : ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L = o.L := by rw [(o.G.fam (o.tau z)).hL, hL]
  have hnj := hN.hnS (o.tau z) ⟨j, hj⟩
  exact (hctx.2 hv ⟨j, hj⟩ lay.uA lay.scA (by rw [hL]; omega) (by rw [hL]; omega)
    (by rw [hUL]; omega))

/-- After the `ctx` call (and the reset of register `26`) the invariant still holds. -/
theorem nik_u_post (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {code smpA preA : ℕ} (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws) {j : ℕ}
    (hj : j < o.F) {s : SlSt} {r r' : Set ℤ} {μ' : ℕ → ℤ}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (hSO : SameOn (fun y => (y < lay.uA ∨ lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L ≤ y) ∧
          (y < lay.scA ∨ lay.scA+(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+
            ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+8) ≤ y)) s.μ μ')
    (hr : s.r ⊆ r) (hrr : r ⊆ r') :
    NikUI o z mem0 live0 g ws out code smpA preA lay j (nikAfter s 26 0 μ' r') := by
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hUL : ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L = o.L := by rw [(o.G.fam (o.tau z)).hL, hL]
  have hnj := hN.hnS (o.tau z) ⟨j, hj⟩
  have hfit := lay.fits rfl
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have htab' := lay.htab
  have hhdr' := lay.hhdr
  have hctxW : h2Q3SCtxW (o.G.fam (o.tau z)).L = 11+3*(o.L+1) := by rw [hL]; rfl
  have hge : h2Q3NIWs o = o.F*(o.L+1)+(11+3*(o.L+1))+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
      o.F*(2*(5^h2QSites x hp+25^h2QSites x hp))+5^h2QSites x hp+2*o.F+16 := rfl
  have h1 := Nat.zero_le (o.F*(2*h2QSites x hp))
  have h2 := Nat.zero_le (o.F*(2*(5^h2QSites x hp+25^h2QSites x hp)))
  have h3 := Nat.zero_le (5^h2QSites x hp)
  have hcap := lay.hcap
  have hhd : lay.hdrA = lay.tabA + o.F*2 := hhdr'
  refine NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN hs (fun y hy => ?_)
    (hr.trans hrr) ?_ ?_
  · refine (hSO y ⟨?_, ?_⟩)
    · rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [left; right; right; right; right] <;> omega
    · rcases hy with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> [left; right; right; right; right] <;> omega
  · obtain ⟨hreg, -⟩ := hs
    simp only [NikIReg, nikAfter, Function.update_apply] at hreg ⊢
    simpa using hreg
  · intro y hy
    have := hs.2.1 y hy
    rw [← this]
    refine hSO y ⟨?_, ?_⟩
    · rcases hy with h' | h' <;> [left; right] <;> omega
    · rcases hy with h' | h' <;> [left; right] <;> omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the table entry store of a unit step

`NikUI.succ_of` adds a finished unit to the invariant; `nik_tab_store` is the effect of the two
stores of the table entry `[ptr, cnt]` of unit `j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

theorem NikUI.succ_of {j : ℕ} {s : SlSt} (hj : j < o.F)
    (h : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (ls : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n))
    (hls : NikLsOk o z code ⟨j, hj⟩ ls) (htab : NikTabF o z ws code lay ⟨j, hj⟩ ls s.μ s.r) :
    NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s := by
  obtain ⟨a, b, c, d, e, f, g', h8⟩ := h
  refine ⟨a, b, c, d, e, f, g', fun f' hf' => ?_⟩
  by_cases hlt : f'.val < j
  · exact h8 f' hlt
  · have : f' = ⟨j, hj⟩ := Fin.ext (by simp at hf' ⊢; omega)
    subst this
    exact ⟨ls, hls, htab⟩

theorem nik_hdr_fits : lay.hdrA+3 ≤ ws + h2Q3NIWs o := lay.fits rfl

/-- The effect of the two stores of the table entry of unit `j`. -/
theorem nik_tab_store (hN : NikNum o) {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (ls : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n)) (hls : NikLsOk o z code ⟨j, hj⟩ ls)
    (ptr : ℕ) (hseg : Seg s.μ ptr (nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).flatten)
    (hdn : oracleLightDenseSpan s.r (ptr : ℤ)
      (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length*2 : ℕ) : ℤ))
    (hrng : ptr+(nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length*2 ≤
          lay.ibA+j*lay.capA+lay.capA ∧
      ((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length = 0 ∨
        lay.ibA+j*lay.capA ≤ ptr)) :
    NikUI o z mem0 live0 g ws out code smpA preA lay (j+1)
      ⟨s.ρ, Function.update (Function.update s.μ (lay.tabA+2*j) (ptr : ℤ)) (lay.tabA+2*j+1)
        (((nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls).length : ℕ) : ℤ),
        insert (((lay.tabA+2*j+1 : ℕ)) : ℤ) (insert ((lay.tabA+2*j : ℕ) : ℤ) s.r)⟩ := by
  set il := nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls with hil
  have hfit := nik_hdr_fits o ws lay
  have hhd := lay.hhdr
  have hcap : j*lay.capA + lay.capA ≤ o.F*lay.capA := by
    have := Nat.mul_le_mul_right lay.capA (show j+1 ≤ o.F from hj)
    nlinarith
  have htb := lay.htab
  have h2F : 2*j+2 ≤ 2*o.F := by omega
  have hu := lay.hu; have hsc := lay.hsc; have hqb := lay.hqb; have hmk := lay.hmk; have hib := lay.hib
  have hLb := Nat.zero_le (o.F*(o.L+1))
  have h5 : 0 < 5^h2QSites x hp := by positivity
  have hprot : ∀ y, NikProt o ws lay j y → y ≠ lay.tabA+2*j ∧ y ≠ lay.tabA+2*j+1 := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · omega
    · omega
    · omega
  have hout : ∀ y, (y < ws ∨ ws+h2Q3NIWs o ≤ y) → y ≠ lay.tabA+2*j ∧ y ≠ lay.tabA+2*j+1 := by
    intro y hy; omega
  have hs2 : NikUI o z mem0 live0 g ws out code smpA preA lay j
      (⟨s.ρ, Function.update (Function.update s.μ (lay.tabA+2*j) (ptr : ℤ)) (lay.tabA+2*j+1)
        ((il.length : ℕ) : ℤ),
        insert (((lay.tabA+2*j+1 : ℕ)) : ℤ) (insert ((lay.tabA+2*j : ℕ) : ℤ) s.r)⟩ : SlSt) := by
    refine NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN hs (fun y hy => ?_) ?_ hs.1 ?_
    · obtain ⟨h1, h2⟩ := hprot y hy
      simp [Function.update_apply, h1, h2]
    · intro a ha; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha)
    · intro y hy
      obtain ⟨h1, h2⟩ := hout y hy
      show Function.update _ _ _ y = _
      simp [Function.update_apply, h1, h2]
      exact hs.2.1 y hy
  refine NikUI.succ_of o z mem0 live0 g ws out code smpA preA lay hj hs2 ls hls ?_
  have hflat : il.flatten.length = il.length*2 := nik_flat_len o z ⟨j, hj⟩ _ ls
  refine ⟨ptr, ?_, ?_, ?_, ?_, hrng⟩
  · intro i hi
    simp at hi
    interval_cases i
    · simp [Function.update_apply]
    · simp [Function.update_apply, hil]
  · intro i hi
    rw [hflat] at hi
    have hne : ptr+i ≠ lay.tabA+2*j ∧ ptr+i ≠ lay.tabA+2*j+1 := by
      obtain ⟨h2, h0 | h1⟩ := hrng
      · omega
      · omega
    show Function.update _ _ _ _ = _
    simp [Function.update_apply, hne.1, hne.2]
    exact hseg i (by rw [hflat]; exact hi)
  · intro i h0 h1
    show _ ∈ insert _ (insert _ _)
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp
  · intro i h0 h1
    show _ ∈ insert _ (insert _ _)
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hdn i h0 h1))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the record facts a unit step reads

The pre-table cell `p+1` of the unit and the samples table cells of `(τ, code, f)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out : ℕ}

/-- The class of a code. -/
abbrev nikCls (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) : (o.G.fam (o.tau z)).Cls :=
  h2Q3ClsOf (o.G.fam (o.tau z)) code

/-- The unit action of unit `f` of the class of a code. -/
abbrev nikAct (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) :
    UnitAct ((o.G.fam (o.tau z)).U f) := o.act (o.tau z) (nikCls o z code) f

/-- The pre-table cell of unit `f`. -/
def nikPreCell (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) : ℕ :=
  o.pre+(z.val*o.F+f.val)*(o.L+1)+(nikAct o z code f).j

/-- The samples-table cell of unit `f`. -/
def nikSmpCell (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) : ℕ :=
  o.smpT+((o.tau z).val*o.NC+code)*o.F+f.val

theorem nik_u_preFacts (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (code : ℕ) (f : Fin o.F) :
    (nikAct o z code f).j ≤ o.L ∧ nikPreCell o z code f < o.r₀ ∧
    (((nikPreCell o z code f : ℕ)) : ℤ) ∈ live0 ∧
    mem0 (nikPreCell o z code f) = (match (nikAct o z code f).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) f) with | none => -1 | some p => (p.val : ℤ)) := by
  obtain ⟨-, -, hsh, -, -⟩ := hB.rec_parts
  obtain ⟨-, -, h3, h4, h5⟩ := hsh
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hj : (nikAct o z code f).j < o.L+1 := by
    have := (nikAct o z code f).hj
    have h2 : ((o.G.fam (o.tau z)).U f).L = (o.G.fam (o.tau z)).L := (o.G.fam (o.tau z)).hL f
    omega
  have hidx : (z.val*o.F+f.val)*(o.L+1)+(nikAct o z code f).j < h2QReqs x hp*o.F*(o.L+1) := by
    have h1 : z.val*o.F+f.val < h2QReqs x hp*o.F := by
      have := z.isLt; have := f.isLt
      nlinarith
    have : (z.val*o.F+f.val+1)*(o.L+1) ≤ h2QReqs x hp*o.F*(o.L+1) := Nat.mul_le_mul_right _ h1
    nlinarith
  have hlt : nikPreCell o z code f < o.r₀ := by unfold nikPreCell; omega
  refine ⟨by omega, hlt, ?_, ?_⟩
  · have := h4 ((z.val*o.F+f.val)*(o.L+1)+(nikAct o z code f).j : ℕ) (by positivity) (by exact_mod_cast hidx)
    simpa [nikPreCell, add_assoc] using this
  · have := (h5 z f).2 ⟨(nikAct o z code f).j, hj⟩
    unfold nikPreCell
    simp only [] at this
    rw [show o.pre+(z.val*o.F+f.val)*(o.L+1)+(nikAct o z code f).j = o.pre+(z.val*o.F+f.val)*(o.L+1)+(⟨(nikAct o z code f).j, hj⟩ : Fin (o.L+1)).val from rfl, this]
    rw [nik_prefix_val]
    cases (nikAct o z code f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) <;> rfl

theorem nik_u_smpFacts (hB : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    {code : ℕ} (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    (f : Fin o.F) :
    nikSmpCell o z code f < o.r₀ ∧ (((nikSmpCell o z code f : ℕ)) : ℤ) ∈ live0 ∧
    ∃ base : ℕ, mem0 (nikSmpCell o z code f) = (base : ℤ) ∧
      base+2*(((o.G.fam (o.tau z)).U f).catalog (nikAct o z code f).j).length ≤ o.r₀ ∧
      ∀ p : (nikAct o z code f).Pre, ∃ ptr : ℕ,
        (((base+2*p.val : ℕ)) : ℤ) ∈ live0 ∧ (((base+2*p.val+1 : ℕ)) : ℤ) ∈ live0 ∧
        Seg mem0 (base+2*p.val) [(ptr : ℤ), ((o.smp (o.tau z) (nikCls o z code) f p).length : ℤ)] ∧
        Seg mem0 ptr ((o.smp (o.tau z) (nikCls o z code) f p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧
        ptr+(o.smp (o.tau z) (nikCls o z code) f p).length ≤ o.r₀ ∧
        oracleLightDenseSpan live0 (ptr : ℤ) ((o.smp (o.tau z) (nikCls o z code) f p).length : ℕ) := by
  obtain ⟨-, -, -, hsmp, -⟩ := hB.rec_parts
  obtain ⟨hs1, hs2, hs3⟩ := hsmp
  have hcc := nik_code_cls o (fun τ => ⟨(hN.hLn τ).2, (hN.hLn τ).1⟩) hN.hNCe z code hcode
  obtain ⟨base, hbase, hlen, hspan, hp⟩ := hs3 (o.tau z) (nikCls o z code) hv f
  rw [hcc] at hbase
  have hidx : ((o.tau z).val*o.NC+code)*o.F+f.val < o.T*o.NC*o.F := by
    have h1 := (o.tau z).isLt
    have h2 := f.isLt
    have : (o.tau z).val*o.NC+code < o.T*o.NC := by nlinarith
    nlinarith
  have hlt : nikSmpCell o z code f < o.r₀ := by unfold nikSmpCell; omega
  refine ⟨hlt, ?_, base, hbase, hlen, fun p => ?_⟩
  · have := hs2 (((o.tau z).val*o.NC+code)*o.F+f.val : ℕ) (by positivity) (by exact_mod_cast hidx)
    simpa [nikSmpCell, add_assoc] using this
  · obtain ⟨ptr, h1, h2, h3, h4⟩ := hp p
    have hp1 : p.val < (((o.G.fam (o.tau z)).U f).catalog ((o.G.fam (o.tau z)).uact (selPolicy C (o.sel (o.tau z))) (nikCls o z code) f).j).length := p.isLt
    have c1 := hspan ((2*p.val : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    have c2 := hspan ((2*p.val+1 : ℕ) : ℤ) (by positivity) (by push_cast; omega)
    refine ⟨ptr, ?_, ?_, h1, h2, h3, h4⟩
    · convert c1 using 1; push_cast; ring
    · convert c2 using 1; push_cast; ring

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): registers and the `none` branch of a unit step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

/-- The registers above `22` are free. -/
theorem NikIReg.of_eq {s s' : SlSt} (h : NikIReg o z g ws out code smpA preA lay s)
    (hx : ∀ x, 1 ≤ x → x ≤ 22 → s'.ρ x = s.ρ x) : NikIReg o z g ws out code smpA preA lay s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := h
  exact ⟨((hx 1 (by norm_num) (by norm_num)).trans h1), ((hx 2 (by norm_num) (by norm_num)).trans h2), ((hx 3 (by norm_num) (by norm_num)).trans h3), ((hx 4 (by norm_num) (by norm_num)).trans h4), ((hx 5 (by norm_num) (by norm_num)).trans h5), ((hx 6 (by norm_num) (by norm_num)).trans h6), ((hx 7 (by norm_num) (by norm_num)).trans h7), ((hx 8 (by norm_num) (by norm_num)).trans h8), ((hx 9 (by norm_num) (by norm_num)).trans h9), ((hx 10 (by norm_num) (by norm_num)).trans h10), ((hx 11 (by norm_num) (by norm_num)).trans h11), ((hx 12 (by norm_num) (by norm_num)).trans h12), ((hx 13 (by norm_num) (by norm_num)).trans h13), ((hx 14 (by norm_num) (by norm_num)).trans h14), ((hx 15 (by norm_num) (by norm_num)).trans h15), ((hx 16 (by norm_num) (by norm_num)).trans h16), ((hx 17 (by norm_num) (by norm_num)).trans h17), ((hx 18 (by norm_num) (by norm_num)).trans h18), ((hx 19 (by norm_num) (by norm_num)).trans h19), ((hx 20 (by norm_num) (by norm_num)).trans h20), ((hx 21 (by norm_num) (by norm_num)).trans h21), ((hx 22 (by norm_num) (by norm_num)).trans h22)⟩

theorem NikUI.regs {j : ℕ} {s s' : SlSt} (hN : NikNum o)
    (h : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (hμ : s'.μ = s.μ) (hr : s.r ⊆ s'.r)
    (hx : ∀ x, 1 ≤ x → x ≤ 22 → s'.ρ x = s.ρ x) :
    NikUI o z mem0 live0 g ws out code smpA preA lay j s' :=
  NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN h (fun y _ => by rw [hμ]) hr
    (NikIReg.of_eq o z g ws out code smpA preA lay h.1 hx) (fun y hy => by rw [hμ]; exact h.2.1 y hy)

theorem nik_items_none {j : ℕ} (hj : j < o.F)
    (hnone : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = none)
    (ls : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n)) :
    nikItemsOf o z (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩ ls = [] := by
  unfold nikItemsOf
  rw [show (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩).prefixIdx
    (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = none from hnone]

theorem nik_u_none (hB : (B : ℤ) ≤ lim.word) (hN : NikNum o) {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s)
    (hnone : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = none)
    (h29 : s.ρ 29 = lay.tabA+2*j) (hsp : lay.tabA+2*j+1 < lim.space) (hBt : lay.tabA+2*j+1 ≤ B) :
    IEnds lim P d (smStmt nikUNone) s.σ s.r 20 fun σ' r' =>
      ∃ s' : SlSt, σ' = s'.σ ∧ s'.r ⊆ r' ∧ s'.ρ 25 = s.ρ 25 ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s' := by
  have hok : smOk nikE0 lim P d B nikUNone s := by
    simp only [smOk, nikUNone, Sm.ok, Sm.step, slRok, slEv, h29, Function.update_apply]
    refine ⟨⟨trivial, by omega, by omega⟩, ⟨⟨trivial, by omega, by omega⟩, by omega, by omega⟩, trivial⟩
  have hseg := nikSeg hB nikUNone s s.r subset_rfl hok
  have hil := nik_items_none o z code hj hnone ([] : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n))
  have hls : NikLsOk o z code ⟨j, hj⟩ ([] : List (Word ((o.G.fam (o.tau z)).U ⟨j, hj⟩).n)) := by
    intro p hp
    rw [show (o.act (o.tau z) (h2Q3ClsOf (o.G.fam (o.tau z)) code) ⟨j, hj⟩).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = none from hnone] at hp
    cases hp
  have hst := nik_tab_store o z mem0 live0 g ws out code smpA preA lay hN hj hs [] hls 0
    (by rw [hil]; simp) (by rw [hil]; intro i h0 h1; simp at h1; omega) (by rw [hil]; exact ⟨by simp, Or.inl rfl⟩)
  rw [hil] at hst
  refine hseg.mono ?_ ?_
  · simp [smCost, Sm.cost, nikUNone, Expr.cost]
  · rintro σ' r' ⟨rfl, hr'⟩
    refine ⟨_, rfl, hr', ?_, ?_⟩
    · simp [smRun, Sm.step, nikUNone]
    · simpa [smRun, Sm.step, nikUNone, slEv, h29] using hst

/-- The unit context persists when the live set grows. -/
theorem nik_ctx_mono {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r r' : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U A ρ μ r u top) (hr : r ⊆ r') :
    H2Q3SCtxAt U A ρ μ r' u top := by
  obtain ⟨catJ, catL, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨catJ, catL, h1, h2q3s7c_in_mono h2 hr le_rfl, h3, h2q3s7c_in_mono h4 hr le_rfl, h5, h6,
    h2q3s7c_in_mono h7 hr le_rfl, h8⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the loads of the `found` branch of a unit step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The loads of the `found` branch: base, pointer, length, and the two addresses. -/
theorem nik_u_found1 (hB : (B : ℤ) ≤ lim.word) (s : SlSt)
    (h28 : 1 ≤ s.ρ 28) (hcell : s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25 < lim.space)
    (hcB : s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25 ≤ B)
    (hF1 : 1 ≤ s.ρ 10)
    (hcl : ((s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25 : ℕ) : ℤ) ∈ s.r)
    (hc0 : 0 ≤ s.μ (s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25))
    (base : ℕ) (hbase : s.μ (s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25) = (base : ℤ))
    (hbp : base + (s.ρ 28 - 1)*2 + 2 < lim.space) (hbB : base + (s.ρ 28 - 1)*2 + 2 ≤ B)
    (hl1 : ((base + (s.ρ 28 - 1)*2 : ℕ) : ℤ) ∈ s.r) (hl2 : ((base + (s.ρ 28 - 1)*2 + 1 : ℕ) : ℤ) ∈ s.r)
    (ptr len : ℕ) (hptr : s.μ (base + (s.ρ 28 - 1)*2) = (ptr : ℤ))
    (hlen : s.μ (base + (s.ρ 28 - 1)*2 + 1) = (len : ℤ))
    (hq : s.ρ 17 + s.ρ 25 * s.ρ 8 * 2 ≤ B) (hqs : s.ρ 25 * s.ρ 8 ≤ B)
    (hi : s.ρ 19 + s.ρ 25 * s.ρ 20 ≤ B) (hi' : s.ρ 25 * s.ρ 20 ≤ B) (hB2 : 2 ≤ B) (hB1 : 1 ≤ B) :
    IEnds lim P d (smStmt nikUFound1) s.σ s.r 60 fun σ' r' =>
      ∃ s4 : SlSt, σ' = s4.σ ∧ s4.r ⊆ r' ∧ s4.μ = s.μ ∧ s4.r = s.r ∧
        (∀ x, x ≤ 27 → s4.ρ x = s.ρ x) ∧ s4.ρ 29 = s.ρ 29 ∧ s4.ρ 28 = s.ρ 28 - 1 ∧
        s4.ρ 32 = ptr ∧ s4.ρ 33 = len ∧ s4.ρ 34 = s.ρ 17 + s.ρ 25 * s.ρ 8 * 2 ∧
        s4.ρ 35 = s.ρ 19 + s.ρ 25 * s.ρ 20 := by
  have hok : smOk nikE0 lim P d B nikUFound1 s := by
    have e3 : (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 ≤ B := by omega
    have e2 : s.ρ 6 * s.ρ 14 + s.ρ 5 ≤ B := le_trans (Nat.le_mul_of_pos_right _ hF1) e3
    have e1 : s.ρ 6 * s.ρ 14 ≤ B := by omega
    have e4 : (s.ρ 28 - 1)*2 ≤ B := by omega
    have e5 : s.ρ 25 * s.ρ 8 * 2 ≤ B := by omega
    simp only [smOk, nikUFound1, Sm.ok, Sm.step, slRok, slEv, Function.update_apply]
    simp (config := {decide := true}) only [if_true, if_false, Nat.reduceEqDiff]
    repeat' constructor
    all_goals first | trivial | omega | skip
    all_goals (simp only [hbase, Int.toNat_natCast]
               first | exact hl1 | exact hl2 | (rw [hptr]; exact Int.natCast_nonneg _) |
                 (rw [hlen]; exact Int.natCast_nonneg _) | omega)
  have hseg := nikSeg hB nikUFound1 s s.r subset_rfl hok
  refine hseg.mono ?_ ?_
  · simp [smCost, Sm.cost, nikUFound1, Expr.cost]
  · rintro σ' r' ⟨rfl, hr'⟩
    refine ⟨_, rfl, hr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (intro x hx
         have h1 : x ≠ 28 := by omega
         have h2 : x ≠ 30 := by omega
         have h3 : x ≠ 31 := by omega
         have h4 : x ≠ 32 := by omega
         have h5 : x ≠ 33 := by omega
         have h6 : x ≠ 34 := by omega
         have h7 : x ≠ 35 := by omega
         simp [smRun, Sm.step, nikUFound1, slEv, Function.update_apply, h1, h2, h3, h4, h5, h6, h7]
         done)
      | simp [smRun, Sm.step, nikUFound1, slEv, Function.update_apply, hbase, hptr, hlen]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the `iroute` call and the stores of a unit step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (z : Fin (h2QReqs x hp)) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (g ws out code smpA preA : ℕ)
  (lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws)

/-- A call followed by a statement, with the result in register `x`. -/
theorem nikCallThen (hB : (B : ℤ) ≤ lim.word) {s : SlSt} {r : Set ℤ} (hr : s.r ⊆ r) {p x : ℕ}
    {args : List Expr} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth)
    (Tc Tr : ℕ) (hp : IMeets lim P p (d+1) (args.map fun e => (slEv s.ρ e : ℤ)) s.μ r T' R)
    (hT : (args.map Expr.cost).sum+2+T' ≤ Tc) (hnn : ∀ ret μ' r', R ret μ' r' → 0 ≤ ret)
    (h : ∀ ret μ' r', R ret μ' r' → IEnds lim P d s₂ (nikAfter s x ret μ' r').σ r' Tr Q) :
    IEnds lim P d (.call p args x ;; s₂) s.σ r (Tc+Tr) Q := by
  refine IEnds.seq Tc (nikCallS hB hr hargs hd Tc hp hT
    (Q := fun σ' r' => ∃ ret μ'', R ret μ'' r' ∧ σ' = ⟨Function.update s.σ.loc x ret, μ''⟩)
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ (by omega)
  rintro σ' r' ⟨ret, μ', hR, rfl⟩
  rw [nikAfter_σ s x ret μ' r' (hnn _ _ _ hR)]
  exact (h ret μ' r' hR).mono (by omega) (fun _ _ h => h)

/-- The list of routed words has at most as many elements as the sample list. -/
theorem nik_len_le {n : ℕ} (l S : List (Word n)) (hn : l.Nodup) (hm : ∀ ω, ω ∈ l → ω ∈ S) :
    l.length ≤ S.length := by
  classical
  calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hn).symm
    _ ≤ S.toFinset.card := Finset.card_le_card (fun ω h => by simpa using hm ω (by simpa using h))
    _ ≤ S.length := List.toFinset_card_le S

/-- The `iroute` call of the `found` branch, and the two stores of the table entry. -/
theorem nik_u_call {c1 : ℕ} {Ai : H2Q3NIAddr} (hIr : H2Q3NIrouteSpec c1 Ai P) (hN : NikNum o)
    (hB : (B : ℤ) ≤ lim.word) (hS : Std lim) {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (hd : d+3 ≤ lim.depth)
    (hword : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word)
    (hC : H2Q3SCtxAt ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩) s.μ s.r lay.uA
      (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L))
    (hBnd : H2Q3SBnd ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩))
    (p : (nikAct o z code ⟨j, hj⟩).Pre)
    (hpref : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = some p)
    (ptr : ℕ)
    (hseg : Seg s.μ ptr ((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).map fun ω => (h2Q3WordCode ω : ℤ)))
    (hspan : oracleLightDenseSpan s.r (ptr : ℤ) ((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length : ℕ))
    (hpl : ptr+(o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length ≤ lay.mkA)
    (hr15 : s.ρ 15 = lay.uA) (hr34 : s.ρ 34 = lay.qbA+j*(h2QSites x hp*2)) (hr32 : s.ρ 32 = ptr)
    (hr33 : s.ρ 33 = (o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length) (hr28 : s.ρ 28 = p.val)
    (hr18 : s.ρ 18 = lay.mkA) (hr35 : s.ρ 35 = lay.ibA+j*lay.capA) (hr29 : s.ρ 29 = lay.tabA+2*j)
    (hsp : lay.tabA+2*j+1 < lim.space) (hBt : lay.tabA+2*j+1 ≤ B) (hB1 : 1 ≤ B) :
    IEnds lim P d (.call Ai.iroute [v 15, v 34, v 32, v 33, v 28, v 18, v 35] 36 ;; smStmt nikUFound2)
      s.σ s.r (c1*(((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length+
        5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+40)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r ⊆ r' ∧ s'.ρ 25 = s.ρ 25 ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s' := by
  have hL : (o.G.fam (o.tau z)).L = o.L := (hN.hLn _).1
  have hUL : ((o.G.fam (o.tau z)).U ⟨j, hj⟩).L = o.L := by rw [(o.G.fam (o.tau z)).hL, hL]
  have hnj := hN.hnS (o.tau z) ⟨j, hj⟩
  have hQ := hs.2.2.2.2.2.2.1 ⟨j, hj⟩
  have hq := lay.qa_le (f := j) hj
  have hmk := lay.hmk
  have hib := lay.hib
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hibj := lay.ib_le (f := j) hj
  have hfit := nik_hdr_fits o ws lay
  have hhd := lay.hhdr
  have hSG := hN.hSG (o.tau z) (nikCls o z code) ⟨j, hj⟩ p
  have h5n : 5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n ≤ 5^(h2QSites x hp) := Nat.pow_le_pow_right (by norm_num) hnj
  have hcapA := lay.hcap
  have h5S : 0 < 5^(h2QSites x hp) := by positivity
  have hcap2 : 2*(o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length ≤ lay.capA := by
    have : 5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n*5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n ≤
        5^(h2QSites x hp)*5^(h2QSites x hp) := Nat.mul_le_mul h5n h5n
    omega
  have hsp' := hS.space_le
  have hctxW : h2Q3SCtxW (o.G.fam (o.tau z)).L = 11+3*(o.L+1) := by rw [hL]; rfl
  have hhp := hIr lim (d+1) ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
    ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩) p (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩)
    (o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p) s.μ s.r lay.uA (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L)
    (lay.qbA+j*(h2QSites x hp*2)) (lay.qbA+j*(h2QSites x hp*2)+2*h2QSites x hp) ptr lay.mkA
    (lay.ibA+j*lay.capA) (h2QSites x hp) hC hBnd hQ hpref hseg hspan (by omega) (by omega) (by omega)
    (by omega) hnj (by omega) hS (by omega) (by rw [hUL]; exact hword)
  have hargs : ∀ e ∈ [v 15, v 34, v 32, v 33, v 28, v 18, v 35], slRok s.ρ B e := by
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have e7 : ([v 15, v 34, v 32, v 33, v 28, v 18, v 35] : List Expr).map (fun e => (slEv s.ρ e : ℤ)) =
      [((lay.uA : ℕ) : ℤ), ((lay.qbA+j*(h2QSites x hp*2) : ℕ) : ℤ), (ptr : ℤ),
        (((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length : ℕ) : ℤ),
        ((p.val : ℕ) : ℤ), ((lay.mkA : ℕ) : ℤ), ((lay.ibA+j*lay.capA : ℕ) : ℤ)] := by
    simp [slEv, hr15, hr34, hr32, hr33, hr28, hr18, hr35]
  rw [← e7] at hhp
  refine (nikCallThen hB subset_rfl hargs (by omega)
    (c1*(((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length+
        5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+9) 31 hhp (by simp [Expr.cost]; omega)
    (fun ret μ' r' ⟨l, hl, _⟩ => by rw [hl]; exact Int.natCast_nonneg _) ?_).mono (by omega) (fun _ _ h => h)
  rintro ret μ' r' ⟨l, rfl, hnd, hmem, hSO, hrr, hdn, hsegl⟩
  set s5 : SlSt := nikAfter s 36 (l.length : ℤ) μ' r' with hs5
  have h5ρ : ∀ x, x ≠ 36 → s5.ρ x = s.ρ x := by
    intro x hx; simp [hs5, nikAfter, Function.update_apply, hx]
  have h536 : s5.ρ 36 = l.length := by simp [hs5, nikAfter]
  have hlSl : l.length ≤ (o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length :=
    nik_len_le l _ hnd (fun ω h => ((hmem ω).1 h).1)
  have hmkib : lay.mkA+5^(h2QSites x hp) = lay.ibA := by omega
  have hSO' : ∀ y, (y < lay.mkA ∨ lay.mkA+5^(h2QSites x hp) ≤ y) →
      (y < lay.ibA+j*lay.capA ∨ lay.ibA+j*lay.capA+2*l.length ≤ y) → μ' y = s.μ y :=
    fun y h1 h2 => hSO y ⟨h1, h2⟩
  have hUI5 : NikUI o z mem0 live0 g ws out code smpA preA lay j s5 := by
    refine NikUI.congr o z mem0 live0 g ws out code smpA preA lay hN hs (fun y hy => ?_) hrr
      (NikIReg.of_eq o z g ws out code smpA preA lay hs.1 (fun x h1 h2 => h5ρ x (by omega)))
      (fun y hy => ?_)
    · apply hSO'
      · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · show μ' y = mem0 y
      rw [hSO' y (by omega) (by omega)]
      exact hs.2.1 y hy
  have hls : NikLsOk o z code ⟨j, hj⟩ l := by
    intro p' hp'
    have := hpref.symm.trans hp'
    obtain rfl := Option.some.inj this
    exact ⟨hnd, hmem⟩
  have hitems : nikItemsOf o z (nikCls o z code) ⟨j, hj⟩ l =
      l.map fun ω => [(p.val : ℤ), (h2Q3WordCode ω : ℤ)] := by
    unfold nikItemsOf
    rw [show (o.act (o.tau z) (nikCls o z code) ⟨j, hj⟩).prefixIdx
      (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = some p from hpref]
  have hst := nik_tab_store o z mem0 live0 g ws out code smpA preA lay hN hj hUI5 l hls
    (lay.ibA+j*lay.capA) (by rw [hitems]; rw [List.flatMap_def] at hsegl; exact hsegl)
    (by rw [hitems, List.length_map]; intro i h0 h1; have := hdn i h0 (by push_cast at h1; omega); push_cast; exact this)
    (by rw [hitems, List.length_map]; rcases Nat.eq_zero_or_pos l.length with h0 | h0
        · exact ⟨by omega, Or.inl h0⟩
        · refine ⟨?_, Or.inr ?_⟩ <;> omega)
  rw [hitems, List.length_map] at hst
  have hok : smOk nikE0 lim P d B nikUFound2 s5 := by
    have h29 : s5.ρ 29 = lay.tabA+2*j := by rw [h5ρ 29 (by omega), hr29]
    simp only [smOk, nikUFound2, Sm.ok, Sm.step, slRok, slEv, h29, Function.update_apply]
    refine ⟨⟨trivial, trivial, by omega⟩, ⟨⟨trivial, by omega, by omega⟩, trivial, by omega⟩, trivial⟩
  have hseg2 := nikSeg hB nikUFound2 s5 r' subset_rfl hok
  refine hseg2.mono ?_ ?_
  · simp [smCost, Sm.cost, nikUFound2, Expr.cost]
  · rintro σ' r'' ⟨rfl, hr''⟩
    refine ⟨_, rfl, hr'', ?_, ?_⟩
    · simp [smRun, Sm.step, nikUFound2, h5ρ 25 (by omega)]
    · have h29 : s5.ρ 29 = lay.tabA+2*j := by rw [h5ρ 29 (by omega), hr29]
      have h35 : s5.ρ 35 = lay.ibA+j*lay.capA := by rw [h5ρ 35 (by omega), hr35]
      simpa [smRun, Sm.step, nikUFound2, slEv, h29, h35, h536] using hst

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUF` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the front of a unit step after `ctx`

The loads of the context's depth `A.j`, the table address, and the signed pre-table cell `p+1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}
  {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws}

/-- The pre-table value of the prefix of unit `j`, as the register `28` holds it. -/
def nikPv (o : H2Q3NObj C x hp) (z : Fin (h2QReqs x hp)) (code : ℕ) (f : Fin o.F) : ℕ :=
  match (nikAct o z code f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
  | none => 0
  | some p => p.val+1

/-- Word facts of the record: `L+1`, `5^{S+1}`, `2S+..` below `B = word`. -/
theorem nik_wfacts (hBeq : (B : ℤ) = lim.word)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) :
    o.L+1 ≤ B ∧ 5^(h2QSites x hp+1) ≤ B ∧ 1 ≤ B := by
  have hw : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)) hBN.hw1
  obtain ⟨a, -, -, c, -⟩ := h2q3s_unitWord_facts (h2QSites x hp) o.L
  have h1 : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ (B : ℤ) := by omega
  have h2 : h2Q3SUnitWord (h2QSites x hp) o.L ≤ B := by exact_mod_cast h1
  exact ⟨by omega, by omega, by omega⟩

theorem nik_u_front (hBeq : (B : ℤ) = lim.word) (hS : Std lim)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    {j : ℕ} (hj : j < o.F) {s1 : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s1) (h25 : s1.ρ 25 = j)
    (hpre : preA = o.pre)
    (hM3 : s1.μ (lay.uA+3) = ((nikAct o z code ⟨j, hj⟩).j : ℤ))
    (hl3 : ((lay.uA+3 : ℕ) : ℤ) ∈ s1.r)
    (rest : Stmt) (T2 : ℕ) (Qr : State → Set ℤ → Prop)
    (hrest : ∀ (s3 : SlSt) (r'' : Set ℤ), s3.r ⊆ r'' → s3.μ = s1.μ → s3.r = s1.r →
      (∀ x, x ≤ 26 → s3.ρ x = s1.ρ x) → s3.ρ 29 = lay.tabA+2*j →
      s3.ρ 27 = (nikAct o z code ⟨j, hj⟩).j → s3.ρ 28 = nikPv o z code ⟨j, hj⟩ →
      IEnds lim P d rest s3.σ r'' T2 Qr) :
    IEnds lim P d (smStmt nikUPre ;; (nikUP ;; rest)) s1.σ s1.r (60+T2) Qr := by
  obtain ⟨hreg, hout0, hlive, -⟩ := hs
  obtain ⟨hj3, hlt, hpl, hpv⟩ := nik_u_preFacts hBN hN code ⟨j, hj⟩
  have hfr := hBN.hfr
  have hws := hBN.hws
  have hrec := hBN.rec_parts
  have hr07 : o.r₀+7 ≤ o.fr₀ := hrec.2.2.2.2
  have hcellEq : s1.μ (nikPreCell o z code ⟨j, hj⟩) = mem0 (nikPreCell o z code ⟨j, hj⟩) :=
    hout0 _ (Or.inl (by omega))
  have hsm := nik_u_smpFacts hBN hN hcode hv ⟨j, hj⟩
  obtain ⟨-, -, base, -, hbl, -⟩ := hsm
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hsB : lim.space ≤ B := by have := hS.space_le; omega
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11, hρ12, hρ13, hρ14, hρ15, hρ16, hρ17,
    hρ18, hρ19, hρ20, hρ21, hρ22⟩ := hreg
  have hfit := nik_hdr_fits o ws lay
  have hsp := hBN.hsp
  have hout := hBN.hout
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have hhd := lay.hhdr
  have htab := lay.htab
  have h5S : 0 < 5^(h2QSites x hp) := by positivity
  have hthm : lay.uA+3 < lim.space := by omega
  have hokA : smOk nikE0 lim P d B nikUPre s1 := by
    simp only [smOk, nikUPre, Sm.ok, Sm.step, slRok, slEv, hρ15, hρ21, h25, Function.update_apply]
    simp (config := {decide := true}) only [if_true, if_false, Nat.reduceEqDiff]
    refine ⟨⟨⟨trivial, by omega, by omega⟩, hthm, hl3, by rw [hM3]; exact Int.natCast_nonneg _⟩,
      ⟨trivial, ⟨trivial, by omega, by omega⟩, by omega⟩, trivial⟩
  have hA := nikSeg hBw nikUPre s1 s1.r subset_rfl hokA
  have hcost : smCost nikE0 nikUPre s1 ≤ 20 := by simp [smCost, Sm.cost, nikUPre, Expr.cost]
  refine IEnds.seq 20 (hA.mono hcost (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, hrA⟩
  have hρA : (smRun nikE0 nikUPre s1).ρ = Function.update (Function.update s1.ρ 27
      (s1.μ (lay.uA+3)).toNat) 29 (lay.tabA+j*2) := by
    simp [smRun, Sm.step, nikUPre, slEv, hρ15, hρ21, h25]
  have hμA : (smRun nikE0 nikUPre s1).μ = s1.μ := by simp [smRun, Sm.step, nikUPre]
  have hrA' : (smRun nikE0 nikUPre s1).r = s1.r := by simp [smRun, Sm.step, nikUPre]
  have hev : slEv (smRun nikE0 nikUPre s1).ρ (v 13 +' (v 2 *' v 10 +' v 25) *' (v 11 +' k 1) +' v 27) =
      nikPreCell o z code ⟨j, hj⟩ := by
    simp [slEv, hρA, Function.update_apply, hρ13, hρ2, hρ10, h25, hρ11, hpre, nikPreCell, hM3]
  have hcs : nikPreCell o z code ⟨j, hj⟩ < lim.space := by
    have := hBN.hfr; have := hBN.hws; have := hBN.hout; have := hBN.hsp; omega
  have hX : (z.val*o.F+j)*(o.L+1) ≤ B := by have := hcs; unfold nikPreCell at this; dsimp only at this; omega
  have hX2 : z.val*o.F+j ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hX
  have hX3 : z.val*o.F ≤ B := by omega
  have hplB : o.pre + (z.val*o.F+j)*(o.L+1) + (nikAct o z code ⟨j, hj⟩).j ≤ B := by
    have := hcs; unfold nikPreCell at this; dsimp only at this; omega
  have hpl' : nikPreCell o z code ⟨j, hj⟩ ≤ B := by omega
  have hldp := nikLdP (P := P) (d := d) hBw 28 (v 13 +' (v 2 *' v 10 +' v 25) *' (v 11 +' k 1) +' v 27)
    (smRun nikE0 nikUPre s1) r' hrA (by
      simp only [slRok, slEv, hρA, Function.update_apply]
      simp (config := {decide := true}) only [if_true, if_false, Nat.reduceEqDiff]
      simp only [hρ13, hρ2, hρ10, h25, hρ11, hpre]
      exact ⟨⟨trivial, ⟨⟨⟨trivial, trivial, hX3⟩, trivial, hX2⟩, ⟨trivial, hB1, hL1⟩, hX⟩, by omega⟩,
        trivial, by rw [hM3, Int.toNat_natCast]; exact hplB⟩) (by rw [hev]; exact hcs)
      (by rw [hev, hrA']; exact hlive hpl) (by
      rw [hev, hμA, hcellEq, hpv]
      rcases (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) with _ | p
      · simp
      · simp only; have := Int.natCast_nonneg p.val; omega) (by
      rw [hev, hμA, hcellEq, hpv]
      rcases hpi : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) with _ | p
      · simp
      · simp only
        have hpl2 : p.val < (((o.G.fam (o.tau z)).U ⟨j, hj⟩).catalog (nikAct o z code ⟨j, hj⟩).j).length := p.isLt
        have : (p.val : ℤ)+1 ≤ B := by
          have : p.val + 1 ≤ B := by have := hBN.hfr; have := hBN.hws; have := hBN.hout; have := hBN.hsp; omega
          exact_mod_cast this
        exact this) hB1
  unfold nikUP
  refine IEnds.seq 40 (hldp.mono (by simp [Expr.cost]) (fun _ _ h => h)) ?_ (by omega)
  rintro σ'' r'' ⟨rfl, hr⟩
  refine (hrest ⟨Function.update (smRun nikE0 nikUPre s1).ρ 28
      ((s1.μ (slEv (smRun nikE0 nikUPre s1).ρ (v 13 +' (v 2 *' v 10 +' v 25) *' (v 11 +' k 1) +' v 27)) + 1).toNat),
      (smRun nikE0 nikUPre s1).μ, (smRun nikE0 nikUPre s1).r⟩ r'' hr hμA hrA' ?_ ?_ ?_ ?_).mono
    ?_ (fun _ _ h => h)
  · intro x hx
    simp [hρA, Function.update_apply, show x ≠ 28 by omega, show x ≠ 27 by omega, show x ≠ 29 by omega]
  · simp [hρA]; omega
  · simp [hρA, hM3]
  · simp only []
    rw [hev, hcellEq, hpv]
    unfold nikPv
    rcases (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) with _ | p
    · simp
    · simp
  · omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUG` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the `found` branch of a unit step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}
  {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws}

theorem nik_u_found {c1 : ℕ} {Ai : H2Q3NIAddr} (hIr : H2Q3NIrouteSpec c1 Ai P)
    (hBeq : (B : ℤ) = lim.word) (hS : Std lim)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (hsm : smpA = o.smpT)
    (hd : d+3 ≤ lim.depth)
    (hC : H2Q3SCtxAt ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩) s.μ s.r lay.uA
      (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L))
    (hBnd : H2Q3SBnd ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩))
    (p : (nikAct o z code ⟨j, hj⟩).Pre)
    (hpref : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = some p)
    (h25 : s.ρ 25 = j) (h28 : s.ρ 28 = p.val+1) (h29 : s.ρ 29 = lay.tabA+2*j) :
    IEnds lim P d (smStmt nikUFound1 ;; (.call Ai.iroute [v 15, v 34, v 32, v 33, v 28, v 18, v 35] 36 ;;
      smStmt nikUFound2)) s.σ s.r
      (c1*(((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length+
        5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+100)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r ⊆ r' ∧ s'.ρ 25 = j ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hsB : lim.space ≤ B := by have := hS.space_le; omega
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  have hws := hBN.hws
  have hfr := hBN.hfr
  have hout := hBN.hout
  have hsp := hBN.hsp
  have hrec := hBN.rec_parts
  have hr07 : o.r₀+7 ≤ o.fr₀ := hrec.2.2.2.2
  obtain ⟨hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7, hρ8, hρ9, hρ10, hρ11, hρ12, hρ13, hρ14, hρ15, hρ16, hρ17,
    hρ18, hρ19, hρ20, hρ21, hρ22⟩ := hs.1
  obtain ⟨hcl0, hclive, base, hbase, hbl, hpp⟩ := nik_u_smpFacts hBN hN hcode hv ⟨j, hj⟩
  obtain ⟨ptr, hl1, hl2, hSegP, hSegS, hptrle, hdns⟩ := hpp p
  have hμeq : ∀ y, y < ws → s.μ y = mem0 y := fun y hy => hs.2.1 y (Or.inl hy)
  have hlive : live0 ⊆ s.r := hs.2.2.1
  have hpl : p.val < (((o.G.fam (o.tau z)).U ⟨j, hj⟩).catalog
      ((o.G.fam (o.tau z)).uact (selPolicy C (o.sel (o.tau z))) (nikCls o z code) ⟨j, hj⟩).j).length := p.isLt
  have hcellR : nikSmpCell o z code ⟨j, hj⟩ = s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25 := by
    simp [nikSmpCell, hρ12, hρ6, hρ14, hρ5, hρ10, h25, hsm]
  have hcR : s.μ (s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25) = (base : ℤ) := by
    rw [← hcellR, hμeq _ (by omega), hbase]
  have hfit := nik_hdr_fits o ws lay
  have hhd := lay.hhdr
  have htab := lay.htab
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have h5S : 0 < 5^(h2QSites x hp) := by positivity
  have hcspace : nikSmpCell o z code ⟨j, hj⟩ < lim.space := by omega
  have hcellB : s.ρ 12 + (s.ρ 6 * s.ρ 14 + s.ρ 5) * s.ρ 10 + s.ρ 25 ≤ B := by omega
  have hp1 : (s.ρ 28 - 1)*2 = 2*p.val := by omega
  have hbpl : base + (s.ρ 28 - 1)*2 + 2 ≤ o.r₀ := by omega
  have hμ0 : s.μ (base + (s.ρ 28 - 1)*2) = (ptr : ℤ) := by
    rw [hμeq _ (by omega), show base + (s.ρ 28 - 1)*2 = base + 2*p.val by omega]
    simpa using hSegP 0 (by simp)
  have hμ1 : s.μ (base + (s.ρ 28 - 1)*2 + 1) = ((o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length : ℤ) := by
    rw [hμeq _ (by omega), show base + (s.ρ 28 - 1)*2 + 1 = base + 2*p.val + 1 by omega]
    simpa using hSegP 1 (by simp)
  have hF1 : 1 ≤ s.ρ 10 := by rw [hρ10]; exact hN.hF0
  have hqB : s.ρ 17 + s.ρ 25 * s.ρ 8 * 2 ≤ B := by
    have := lay.qa_le (f := j) hj
    rw [hρ17, hρ8, h25]
    have e : lay.qbA + j*(h2QSites x hp*2) + h2QSites x hp*2 ≤ lay.mkA := this
    have : j*(h2QSites x hp*2) = j*h2QSites x hp*2 := by ring
    omega
  have hq2 : s.ρ 25 * s.ρ 8 ≤ B := by omega
  have hibb := lay.ib_le (f := j) hj
  have hi : s.ρ 19 + s.ρ 25 * s.ρ 20 ≤ B := by rw [hρ19, hρ20, h25]; omega
  have hi' : s.ρ 25 * s.ρ 20 ≤ B := by rw [hρ20, h25]; omega
  have hB2 : 2 ≤ B := by
    have : 5^(h2QSites x hp+1) = 5^(h2QSites x hp)*5 := pow_succ _ _
    omega
  have hword : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (h2Q3SOwnW_pos C)) hBN.hw1
  refine IEnds.seq 60 (nik_u_found1 hBw s (by omega) (by rw [← hcellR]; exact hcspace) hcellB hF1
    (by rw [← hcellR]; exact hlive hclive) (by rw [hcR]; positivity) base hcR (by omega) (by omega)
    (by rw [show base + (s.ρ 28 - 1)*2 = base + 2*p.val by omega]; exact hlive hl1)
    (by rw [show base + (s.ρ 28 - 1)*2 + 1 = base + 2*p.val + 1 by omega]; exact hlive hl2)
    ptr (o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length hμ0 hμ1 hqB hq2 hi hi' hB2 hB1) ?_ (by omega)
  rintro σ' r' ⟨s4, rfl, hr4, hμ4, hr4', hx4, h29', h28', h32, h33, h34, h35⟩
  have hsub : s.r ⊆ r' := hr4' ▸ hr4
  have hUI4 : NikUI o z mem0 live0 g ws out code smpA preA lay j (⟨s4.ρ, s4.μ, r'⟩ : SlSt) :=
    NikUI.regs o z mem0 live0 g ws out code smpA preA lay hN hs (by simp [hμ4]) hsub
      (fun x h1 h2 => hx4 x (by omega))
  have hcall := nik_u_call o z mem0 live0 g ws out code smpA preA lay hIr hN hBw hS hj hUI4 hd hword
    (by rw [hμ4]; exact nik_ctx_mono hC hsub) hBnd p hpref ptr
    (by intro i hi; show s4.μ (ptr+i) = _; rw [hμ4, hμeq _ (by simp at hi; omega)]; exact hSegS i hi)
    (fun i h0 h1 => hsub (hlive (hdns i h0 h1))) (by omega)
    (by show s4.ρ 15 = _; rw [hx4 15 (by omega), hρ15])
    (by show s4.ρ 34 = _; rw [h34, hρ17, hρ8, h25]; ring)
    (by show s4.ρ 32 = _; exact h32) (by show s4.ρ 33 = _; exact h33)
    (by show s4.ρ 28 = _; rw [h28']; omega)
    (by show s4.ρ 18 = _; rw [hx4 18 (by omega), hρ18])
    (by show s4.ρ 35 = _; rw [h35, hρ19, hρ20, h25])
    (by show s4.ρ 29 = _; rw [h29', h29]) (by omega) (by omega) hB1
  refine hcall.mono (by omega) ?_
  rintro σ'' r'' ⟨s', h1, h2, h3, h4⟩
  exact ⟨s', h1, h2, by rw [h3]; show s4.ρ 25 = j; rw [hx4 25 (by omega), h25], h4⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersIncKUH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `incid`, I2 `ireq` (`h2q3nik_`): the test of a unit step and the whole step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}
  {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {o : H2Q3NObj C x hp}
  {z : Fin (h2QReqs x hp)} {mem0 : ℕ → ℤ} {live0 : Set ℤ} {g ws out code smpA preA : ℕ}
  {lay : NikLay o.F o.L (h2QSites x hp) (5^(h2QSites x hp)) ws}

open Classical in
theorem nik_lam_some (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code)) {j : ℕ}
    (hj : j < o.F) (p : (nikAct o z code ⟨j, hj⟩).Pre)
    (hpref : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = some p) :
    h2Q3NLam o z code ⟨j, hj⟩ = (o.smp (o.tau z) (nikCls o z code) ⟨j, hj⟩ p).length := by
  unfold h2Q3NLam
  rw [if_pos hv]
  simp only [hpref]

/-- The test on the pre-table value: no prefix (store `[0,0]`), or the `iroute` call. -/
theorem nik_u_ite {c1 : ℕ} {Ai : H2Q3NIAddr} (hIr : H2Q3NIrouteSpec c1 Ai P)
    (hBeq : (B : ℤ) = lim.word) (hS : Std lim)
    (hBN : NikB C Q Nb M ε ps lim o z mem0 live0 g ws out) (hN : NikNum o)
    (hcode : code < o.NC) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor (nikCls o z code))
    {j : ℕ} (hj : j < o.F) {s : SlSt}
    (hs : NikUI o z mem0 live0 g ws out code smpA preA lay j s) (hsm : smpA = o.smpT)
    (hd : d+3 ≤ lim.depth)
    (hC : H2Q3SCtxAt ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩) s.μ s.r lay.uA
      (lay.uA+h2Q3SCtxW (o.G.fam (o.tau z)).L))
    (hBnd : H2Q3SBnd ((o.G.fam (o.tau z)).U ⟨j, hj⟩) (nikAct o z code ⟨j, hj⟩)
      ((o.G.fam (o.tau z)).clsρ (nikCls o z code) ⟨j, hj⟩))
    (h25 : s.ρ 25 = j) (h28 : s.ρ 28 = nikPv o z code ⟨j, hj⟩) (h29 : s.ρ 29 = lay.tabA+2*j) :
    IEnds lim P d (.ite (Cn.eq (v 28) (k 0)).cond (smStmt nikUNone)
      (smStmt nikUFound1 ;; (.call Ai.iroute [v 15, v 34, v 32, v 33, v 28, v 18, v 35] 36 ;;
        smStmt nikUFound2))) s.σ s.r
      (c1*((h2Q3NLam o z code ⟨j, hj⟩+5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+120)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ s'.r ⊆ r' ∧ s'.ρ 25 = j ∧
        NikUI o z mem0 live0 g ws out code smpA preA lay (j+1) s' := by
  have hBw : (B : ℤ) ≤ lim.word := hBeq.le
  have hsB : lim.space ≤ B := by have := hS.space_le; omega
  obtain ⟨hL1, h5B, hB1⟩ := nik_wfacts hBeq hBN
  have hfit := nik_hdr_fits o ws lay
  have hhd := lay.hhdr
  have htab := lay.htab
  have hu := lay.hu
  have hsc := lay.hsc
  have hqb := lay.hqb
  have hmk := lay.hmk
  have hib := lay.hib
  have h5S : 0 < 5^(h2QSites x hp) := by positivity
  have hws := hBN.hws
  have hout := hBN.hout
  have hsp := hBN.hsp
  refine nikIteS hBw (r := s.r) (Cn.eq (v 28) (k 0)) ⟨trivial, Nat.zero_le _⟩ (T₁ := 20) (T₂ := c1*((h2Q3NLam o z code ⟨j, hj⟩+5^((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*
        (((o.G.fam (o.tau z)).U ⟨j, hj⟩).n+1)*(((o.G.fam (o.tau z)).U ⟨j, hj⟩).L+2))+100) ?_ ?_ ?_
  · intro hb
    have h0 : s.ρ 28 = 0 := by
      have := hb; simp only [Cn.b, slEv] at this; exact of_decide_eq_true this
    have hnone : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) = none := by
      unfold nikPv at h28
      rcases hpi : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) with _ | p
      · rfl
      · rw [hpi] at h28; simp at h28; omega
    exact (nik_u_none o z mem0 live0 g ws out code smpA preA lay hBw hN hj hs hnone h29
      (by omega) (by omega)).mono (by omega) (fun σ' r' ⟨s', h1, h2, h3, h4⟩ => ⟨s', h1, h2, by rw [h3, h25], h4⟩)
  · intro hb
    have h0 : ¬ s.ρ 28 = 0 := by
      have := hb; simp only [Cn.b, slEv] at this; exact of_decide_eq_false this
    unfold nikPv at h28
    rcases hpi : (nikAct o z code ⟨j, hj⟩).prefixIdx (o.G.qword (o.tau z) (o.D.query z) ⟨j, hj⟩) with _ | p
    · rw [hpi] at h28; simp at h28; omega
    · rw [hpi] at h28; simp only at h28
      have := nik_u_found hIr hBeq hS hBN hN hcode hv hj hs hsm hd hC hBnd p hpi h25 h28 h29
      rw [nik_lam_some hv hj p hpi]
      exact this
  · simp [Cn.cost, Expr.cost]
    omega

end

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py
