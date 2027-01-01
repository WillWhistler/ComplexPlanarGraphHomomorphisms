module

public import SymPlGH.Decision.Even.Exist.CertFrameRead
public import Mathlib.Data.Bool.Basic

/-!
# The checks of an even certificate at its frame

Section 42 and Theorems 42.1 and 42.2: the integer checks of an even certificate pass at
the parts of a well-formed frame. A frame is well formed (`FrameOK`) at a cyclic datum when its counts are positive,
its indices point into their lists, its currents carry their dual currents, its products and transports cover the
pairs and the letters, its vertex coupons cover the field pairs of the datum, its blocks end at names, its paths and
generators are well formed and cover the blocks. At such a frame the roles pass their checks (`rolesOK_frame`,
`entOK_frame`, `cpnOK_frame`, `baseOK_frame`, `bankOK_frame`, `udecOK_frame`, `pcOK_frame`, `ogOK_frame`), the block
maps are generators (`blocksGenB_frame`), and the integer data pass the checks of the layout and of the cyclic datum
(`evenCore_frame`, `cycB_frame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.Decision.Branch

namespace CertFrame

variable (F : CertFrame) (ex : List (List MTok × List MTok))

/-! ### Words and dimensions -/

/-- The dimension of a word under the frame roles is its frame dimension. -/
theorem wdim_roles (W : Word) : wdim F.roles W = F.wd W := by
  unfold wdim wd; rw [roles_dim]

/-- The dimension of a string under the frame roles is the frame dimension of its word. -/
theorem strDim_roles (S : EntString) : strDim F.roles S = F.wd S.1 := by
  unfold strDim wd; rw [roles_dim]

/-- The frame dimension of a one-letter word is the dimension of the letter. -/
theorem wd_single (a : Letter) : F.wd [a] = F.dimL a.1 := by simp [wd, dimsOf]

/-- A term of the frame is well formed: its first vacuum is a current of the shore `R`, its second one of `L`. -/
def TermOK (v : FTerm) : Prop :=
  (∀ i, v.1 = some i → i < F.nC ∧ (F.cur i).1 = true) ∧ (∀ i, v.2 = some i → i < F.nC ∧ (F.cur i).1 = false)

/-- **A well-formed frame** at the cyclic datum `d`. -/
structure FrameOK (d : CycCode) : Prop where
  q_pos : 0 < F.q
  N_pos : 0 < F.N
  replica : F.q₀ ^ 4 = F.q
  labels : d.2.2.1 = F.q₀
  modDvd : d.2.1 ∣ 2 * F.N
  ldim_pos : ∀ x < F.nL, 0 < F.ldim x
  xs_lt : ∀ sh j, 1 ≤ j → j ≤ F.N → F.xs sh j < F.nL
  cur_lt : ∀ i < F.nC, (F.cur i).2.1.1 < F.nL
  cur_dual : ∀ i < F.nC, (F.cur i).2.2 < F.nC ∧ (F.cur (F.cur i).2.2).1 = (F.cur i).1 ∧
    (F.cur (F.cur i).2.2).2.1 = ((F.cur i).2.1.1, !(F.cur i).2.1.2)
  cur_nodup : (F.curs.map fun m => m.2.1).Nodup
  prod_ok : ∀ p < F.nP, (F.prod p).1 < F.nC ∧ (F.prod p).2.1 < F.nC ∧ (F.prod p).2.2 < F.nC ∧
    (F.cur (F.prod p).2.2).1 = (F.cur (F.prod p).1).1
  prod_cover : ∀ i < F.nC, ∀ j < F.nC, (F.cur i).1 = (F.cur j).1 →
    ∃ p < F.nP, (F.prod p).1 = i ∧ (F.prod p).2.1 = j
  trans_ok : ∀ t < F.nT, (F.tr t).1.1 < F.nL ∧ (F.tr t).2.1 < F.nC ∧ (F.tr t).2.2 < F.nC ∧
    (F.cur (F.tr t).2.2).1 = (F.cur (F.tr t).2.1).1
  trans_cover : ∀ x < F.nL, ∀ b : Bool, ∀ i < F.nC, ∃ t < F.nT, (F.tr t).1 = (x, b) ∧ (F.tr t).2.1 = i
  jn_term : ∀ sh j, 1 ≤ j → j ≤ F.N → F.TermOK (F.jnT sh j)
  edge_term : F.TermOK F.edgeT
  vn_ok : ∀ sh, ∀ n < F.nV sh, 1 ≤ (F.vn sh n).1 ∧ (F.vn sh n).1 ≤ F.N ∧ (F.vn sh n).2.2.1 < F.nL ∧
    (F.vn sh n).2.1 < (shorePairs d sh).length ∧ F.TermOK (F.vn sh n).2.2.2
  vn_cover : ∀ sh, ∀ p < (shorePairs d sh).length, patZero ((shorePairs d sh).getD p (0, [])).2 = false →
    ∀ g, 1 ≤ g → g ≤ F.N → 2 * g % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1 →
      ∃ n < F.nV sh, (F.vn sh n).2.1 = p ∧ (F.vn sh n).1 = g
  bcode_le : ∀ c ≤ F.nrem, ∀ l < F.nrem, ∀ k < F.bm c l, F.bcode c l k ≤ F.nN
  bcode_unit : ∀ l < F.nN, ∀ k < F.bm 0 l, F.bcode 0 l k ≠ 0
  path_zero : F.path 0 = []
  path_lt : ∀ k ≤ F.nN, ∀ a ∈ pathWord (F.path k), a.1 < F.nL
  gen_ok : ∀ g < F.nG, (F.gen g).1.1 ≤ F.nN ∧ (F.gen g).1.2.1.1 < F.nL ∧
    (F.gen g).1.2.2 < F.bm (F.gen g).1.1 (pieceRem F.nN (F.gen g).1.2.1) ∧ (F.gen g).2 ≠ [] ∧
    ∀ v ∈ (F.gen g).2, F.TermOK v
  gen_cover : ∀ k ≤ F.nN, ∀ x < F.nL, ∀ b : Bool, ∀ j < F.bm k (pieceRem F.nN (x, b)),
    ∃ g < F.nG, (F.gen g).1 = (k, (x, b), j)

variable {F} {d : CycCode}

/-! ### The literal unit columns -/

/-- Every letter unit dimension is a unit dimension. -/
theorem mem_unitDims_letters {d' : ℕ} (h : d' ∈ F.unitsLetters) : d' ∈ F.unitDims := by
  simp only [unitDims, List.mem_append, h, true_or]

/-- The products of a letter dimension with itself and with `q` are unit dimensions. -/
theorem ldim_unit {x : ℕ} (hx : x < F.nL) : F.ldim x ∈ F.unitDims ∧ F.ldim x * F.ldim x ∈ F.unitDims ∧
    F.ldim x * F.q * F.ldim x ∈ F.unitDims ∧ F.ldim x * F.q ∈ F.unitDims ∧ F.q * F.ldim x ∈ F.unitDims := by
  have key : ∀ d' ∈ [F.ldim x, F.ldim x * F.ldim x, F.ldim x * F.q * F.ldim x, F.ldim x * F.q, F.q * F.ldim x],
      d' ∈ F.unitDims := fun d' hd => mem_unitDims_letters (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx, hd⟩)
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- One is a unit dimension. -/
theorem one_unit : 1 ∈ F.unitDims := by
  have h : 1 ∈ [1, F.wd F.edgeW] := by simp
  simp only [unitDims, List.mem_append, h, true_or, or_true]

/-- The dimension of the edge word is a unit dimension. -/
theorem edge_unit : F.wd F.edgeW ∈ F.unitDims := by
  have h : F.wd F.edgeW ∈ [1, F.wd F.edgeW] := by simp
  simp only [unitDims, List.mem_append, h, true_or, or_true]

/-- The dimension of every junction word is a unit dimension. -/
theorem jn_unit {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) : F.wd (F.jnW sh j) ∈ F.unitDims := by
  have h : F.wd (F.jnW sh j) ∈ F.unitsJn := by
    refine List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_map.2 ⟨j - 1, List.mem_range.2 (by omega), ?_⟩⟩
    rw [Nat.sub_add_cancel h1]
  simp only [unitDims, List.mem_append, h, true_or, or_true]

/-- The dimension of every vertex word is a unit dimension. -/
theorem vn_unit {sh : Bool} {n : ℕ} (hn : n < F.nV sh) : F.wd (F.vnW sh n) ∈ F.unitDims := by
  have h : F.wd (F.vnW sh n) ∈ F.unitsVn :=
    List.mem_flatMap.2 ⟨sh, by cases sh <;> simp, List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩⟩
  simp only [unitDims, List.mem_append, h, true_or, or_true]

/-- The dimensions of the words of every generator are unit dimensions. -/
theorem gen_unit {g : ℕ} (hg : g < F.nG) : F.wd (F.genW g) ∈ F.unitDims ∧ F.wd (F.genOutW g) ∈ F.unitDims ∧
    F.wd (F.genInW g) ∈ F.unitDims := by
  have key : ∀ d' ∈ [F.wd (F.genW g), F.wd (F.genOutW g), F.wd (F.genInW g)], d' ∈ F.unitDims := by
    intro d' hd
    have h : d' ∈ F.unitsGen := List.mem_flatMap.2 ⟨g, List.mem_range.2 hg, hd⟩
    simp only [unitDims, List.mem_append, h, or_true]
  exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- The Boolean conjunction of two true values is true. -/
alias band := Bool.and_intro

/-- A disjunction with a true right side is true. -/
alias bor_right := Bool.or_inr

/-- A disjunction with a true left side is true. -/
alias bor_left := Bool.or_inl

/-- Every unit slot of a unit dimension passes the unit slot check. -/
theorem unitSlotB_of {d' a : ℕ} (hd : d' ∈ F.unitDims) (ha : a < d') :
    unitSlotB (F.parts.shapeWith ex) (F.roles.unitSlots d' a) d' a = true := by
  rw [F.roles_unitSlots hd ha]
  simp only [unitSlotB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨F.pos_lt ex (mem_unit hd ha), F.mats_getD_pos ex (mem_unit hd ha)⟩

/-- Every unit slot of a unit dimension passes the unit slot test. -/
theorem unitsAll_of {d' : ℕ} (hd : d' ∈ F.unitDims) :
    ((List.range d').all fun a => unitSlotB (F.parts.shapeWith ex) (F.roles.unitSlots d' a) d' a) = true :=
  List.all_eq_true.2 fun _ ha => unitSlotB_of ex hd (List.mem_range.1 ha)

/-- The slot of every slot name passes the size test with its listed size. -/
theorem slotSizeB_of {n : SlotName} (h : n ∈ F.slotNames) {r c : ℕ} (hr : (F.szOf n).1 = r) (hc : (F.szOf n).2 = c) :
    slotSizeB (F.parts.shapeWith ex) (F.pos n) r c = true := by
  simp only [slotSizeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨F.pos_lt ex h, (F.rows_pos ex h).trans hr⟩, (F.cols_pos ex h).trans hc⟩

/-! ### The roles of the table -/

/-- Under the frame conditions, every letter of a decoder word is below `nL`. -/
theorem decs_letters (FO : F.FrameOK d) {D' : RoleDecoder} (h : D' ∈ F.decs) : ∀ a ∈ D'.2.2.1, a.1 < F.nL := by
  rcases F.mem_decs h with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨sh, n, hn, rfl⟩
  · simp
  · simp
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact FO.cur_lt i hi
  · intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact (FO.vn_ok sh n hn).2.2.1

/-- The slot of every decoder has size `q × dim`. -/
theorem decs_slot {D' : RoleDecoder} (h : D' ∈ F.decs) :
    slotSizeB (F.parts.shapeWith ex) D'.2.2.2 F.q (dimsOf F.roles.dim D'.2.2.1).prod = true := by
  rcases F.mem_decs h with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨sh, n, hn, rfl⟩
  · exact slotSizeB_of ex mem_ones rfl rfl
  · exact slotSizeB_of ex mem_ones rfl rfl
  · exact slotSizeB_of ex (mem_rdec hi) rfl rfl
  · exact slotSizeB_of ex (mem_vns hn).1 rfl rfl

/-- **The roles of the table pass their check.** -/
theorem rolesOK_frame (FO : F.FrameOK d) : rolesOK (F.parts.shapeWith ex) F.lay F.roles = true := by
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨FO.q_pos, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro e he
    rw [roles_letters, List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    rw [List.mem_range] at hx
    have hd : F.roles.dim x = F.ldim x := F.roles_dim_of_lt hx
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact slotSizeB_of ex (mem_pass hx false false) (by simp [szOf, hd, letterRec, lay_P])
        (by simp [szOf, hd, letterRec, lay_P])
    · exact slotSizeB_of ex (mem_pass hx false true) (by simp [szOf, hd, letterRec, lay_P])
        (by simp [szOf, hd, letterRec, lay_P])
    · exact slotSizeB_of ex (mem_pass hx true false) (by simp [szOf, hd, letterRec, lay_P])
        (by simp [szOf, hd, letterRec, lay_P])
    · exact slotSizeB_of ex (mem_pass hx true true) (by simp [szOf, hd, letterRec, lay_P])
        (by simp [szOf, hd, letterRec, lay_P])
    · exact fun a ha => unitSlotB_of ex (ldim_unit hx).1 (List.mem_range.1 ha)
    · exact slotSizeB_of ex mem_cross rfl rfl
    · exact slotSizeB_of ex mem_cross rfl rfl
  · exact slotSizeB_of ex mem_had rfl rfl
  · exact slotSizeB_of ex mem_cross rfl rfl
  · intro c hc
    rw [roles_coupons] at hc
    exact absurd hc List.not_mem_nil
  · intro D' hD
    rw [roles_decoders] at hD
    refine ⟨decs_slot ex hD, fun a ha => ?_⟩
    rw [length_letters]
    exact decs_letters FO hD a ha

/-- **The decoders are based at the source one.** -/
theorem baseOK_frame (FO : F.FrameOK d) : baseOK (F.parts.shapeWith ex) F.lay F.roles = true := by
  simp only [baseOK, Bool.and_eq_true, List.all_eq_true]
  refine ⟨rolesOK_frame ex FO, fun D' hD => ?_⟩
  rw [roles_decoders] at hD
  have hl := decs_letters FO hD
  rcases F.mem_decs hD with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨sh, n, hn, rfl⟩
  · rfl
  · rfl
  · simp only [chainB, decide_eq_true_eq, chainEnd, List.foldl, letterPathOf, F.rolePath_eq (FO.cur_lt i hi)]
    cases (F.cur i).2.1.2 <;> rfl
  · simp only [chainB, decide_eq_true_eq, chainEnd, List.foldl, letterPathOf,
      F.rolePath_eq (FO.vn_ok sh n hn).2.2.1]
    rfl

/-- **The decoders of the unit pass their check.** -/
theorem udecOK_frame (FO : F.FrameOK d) : udecOK (F.parts.shapeWith ex) F.lay F.roles udecRoles = true := by
  simp only [udecOK, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
  refine ⟨rolesOK_frame ex FO, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · show 0 < F.decs.length; rw [length_decs, nDec]; omega
  · rw [udec_eq]
  · rw [udec_eq]
  · show 1 < F.decs.length; rw [length_decs, nDec]; omega
  · rw [udec_eq]
  · rw [udec_eq]

/-! ### The entrance -/

/-- For `N > 0` and `1 ≤ j ≤ N`, the predecessor grade lies between `1` and `N`. -/
theorem predGrade_le {N j : ℕ} (hN : 0 < N) (h1 : 1 ≤ j) (hj : j ≤ N) : 1 ≤ predGrade N j ∧ predGrade N j ≤ N := by
  unfold predGrade
  split_ifs <;> omega

/-- Under the frame checks the dimension of a junction string is the dimension of its letter. -/
theorem str_dim (FO : F.FrameOK d) {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    strDim F.roles (F.entRoles.str sh j) = F.ldim (F.xs sh j) := by
  rw [strDim_roles, F.ent_str h1 hj, wd_single, F.dimL_of_lt (FO.xs_lt sh j h1 hj)]

/-- **The strings of a shore pass their check.** -/
theorem strOK_frame (FO : F.FrameOK d) (sh : Bool) :
    strOK (F.parts.shapeWith ex) F.lay F.roles F.entRoles sh = true := by
  simp only [strOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨by rw [ent_strings, length_strings]; rfl, fun S hS => ?_⟩
  rw [ent_strings, strings, List.mem_map] at hS
  obtain ⟨j, hj, rfl⟩ := hS
  rw [List.mem_range] at hj
  have hx := FO.xs_lt sh (j + 1) (by omega) (by omega)
  have hdim : strDim F.roles ([(F.xs sh (j + 1), false)], F.pos (.vec sh (j + 1)), F.pos (.vecT sh (j + 1))) =
      F.ldim (F.xs sh (j + 1)) := by
    rw [strDim_roles, wd_single, F.dimL_of_lt hx]
  have hm := mem_strs (F := F) (sh := sh) (j := j + 1) (by omega) (by omega)
  refine ⟨⟨⟨fun a ha => ?_, slotSizeB_of ex hm.1 rfl rfl⟩, slotSizeB_of ex hm.2.1 rfl rfl⟩, ?_⟩
  · simp only [List.mem_singleton] at ha
    subst ha
    rw [length_letters]
    exact hx
  · rw [hdim]
    exact fun a ha => unitSlotB_of ex (ldim_unit hx).1 (List.mem_range.1 ha)

/-- **The entrance roles pass their check.** -/
theorem entOK_frame (FO : F.FrameOK d) : entOK (F.parts.shapeWith ex) F.lay F.roles F.entRoles = true := by
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq]
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  have hN := FO.N_pos
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨rolesOK_frame ex FO, hN⟩, slotSizeB_of ex mem_zeta rfl rfl⟩, ?_⟩, ?_⟩, strOK_frame ex FO false⟩,
    strOK_frame ex FO true⟩, ?_⟩, slotSizeB_of ex mem_one rfl rfl⟩, slotSizeB_of ex mem_one rfl rfl⟩
  · rw [ent_gauge]; exact slotSizeB_of ex mem_ones rfl rfl
  · rw [ent_gauge]; exact slotSizeB_of ex mem_ones rfl rfl
  · refine slotSizeB_of ex mem_edge ?_ rfl
    rw [F.str_dim FO h1 hN, F.str_dim FO h1 hN]
    simp [szOf, wdim_roles, wd, dimsOf, edgeW, F.dimL_of_lt (FO.xs_lt true 1 h1 hN),
      F.dimL_of_lt (FO.xs_lt false 1 h1 hN)]

/-! ### The coupons -/

/-- The vacuum reference of a valid current index passes the vacuum check. -/
theorem vacOK_vref (FO : F.FrameOK d) {o : Option ℕ} (ho : ∀ i, o = some i → i < F.nC) :
    vacOK (F.parts.shapeWith ex) F.roles (F.vref o) = true := by
  cases o with
  | none => rfl
  | some i =>
    have hi := ho i rfl
    simp only [vacOK, vref, Option.map_some, Option.elim, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [length_letters]; exact FO.cur_lt i hi, slotSizeB_of ex (mem_vac hi) rfl rfl⟩

/-- **A coupon of the frame in normal form passes its check**: its terms, held in slots of their sizes, have
vacua of currents, its word is a word of letters, its column has its size and its dimension has unit columns. -/
theorem nfOK_frame (FO : F.FrameOK d) {cp : NFCoupon} {C : SlotName} (hne : cp.2.2 ≠ []) (hlet : ∀ a ∈ cp.1, a.1 < F.nL)
    (hC : cp.2.1 = F.pos C) (hCm : C ∈ F.slotNames) (hCs : F.szOf C = (wdim F.roles cp.1, 1))
    (hterms : ∀ t ∈ cp.2.2, ∃ J v, t = F.term J v ∧ J ∈ F.slotNames ∧
      F.szOf J = (wdim F.roles cp.1, wdim F.roles (termWord t)) ∧ (∀ i, v.1 = some i → i < F.nC) ∧
      (∀ i, v.2 = some i → i < F.nC))
    (hu : F.wd cp.1 ∈ F.unitDims) : nfOK (F.parts.shapeWith ex) F.roles cp = true := by
  simp only [nfOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨⟨⟨?_, fun a ha => ?_⟩, ?_⟩, fun t ht => ?_⟩, ?_⟩
  · cases h : cp.2.2 with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  · rw [length_letters]; exact hlet a ha
  · rw [hC]; exact slotSizeB_of ex hCm (by rw [hCs]) (by rw [hCs])
  · obtain ⟨J, v, rfl, hJ, hJs, h1, h2⟩ := hterms t ht
    exact ⟨⟨slotSizeB_of ex hJ (by rw [hJs]) (by rw [hJs]), vacOK_vref ex FO h1⟩, vacOK_vref ex FO h2⟩
  · rw [wdim_roles]
    exact fun a ha => unitSlotB_of ex hu (List.mem_range.1 ha)

/-- Under the term conditions, both currents of a term are below `nC`. -/
theorem termOK_lt {v : FTerm} (h : F.TermOK v) :
    (∀ i, v.1 = some i → i < F.nC) ∧ (∀ i, v.2 = some i → i < F.nC) :=
  ⟨fun i hi => (h.1 i hi).1, fun i hi => (h.2 i hi).1⟩

/-- Under the frame checks the junction word is the string followed by the bent first and
    predecessor strings. -/
theorem jnW_eq (FO : F.FrameOK d) {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    F.jnW sh j = (F.entRoles.str sh j).1 ++ (bentW (F.entRoles.str sh 1).1 ++
      bentW (F.entRoles.str sh (predGrade F.lay.N j)).1) := by
  have hp := predGrade_le FO.N_pos h1 hj
  rw [lay_N, F.ent_str h1 hj, F.ent_str le_rfl FO.N_pos, F.ent_str hp.1 hp.2]
  rfl

/-- **The junction of a shore and a grade passes its check.** -/
theorem jnOK_frame (FO : F.FrameOK d) {sh : Bool} {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ F.N) :
    jnOK (F.parts.shapeWith ex) F.lay F.roles F.entRoles F.cpnRoles sh j = true := by
  simp only [jnOK, Bool.and_eq_true, decide_eq_true_eq]
  have hp := predGrade_le FO.N_pos h1 hj
  have hx := FO.xs_lt sh j h1 hj
  refine ⟨⟨by rw [F.cpn_jn h1 hj, ← F.jnW_eq FO h1 hj]; rfl, ?_⟩, ?_⟩
  · rw [F.ent_str h1 hj, wdim_roles, wd_single, F.dimL_of_lt hx]
    exact FO.ldim_pos _ hx
  · rw [F.cpn_jn h1 hj]
    have hlt := termOK_lt (FO.jn_term sh j h1 hj)
    refine nfOK_frame ex FO (C := .jnCol sh j) (by simp [jnCp]) ?_ rfl (mem_strs h1 hj).2.2.1 rfl ?_ (jn_unit h1 hj)
    · intro a ha
      simp only [jnCp, jnW, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hx
      · exact FO.xs_lt sh 1 le_rfl FO.N_pos
      · exact FO.xs_lt sh _ hp.1 hp.2
    · intro t ht
      simp only [jnCp, List.mem_singleton] at ht
      exact ⟨_, _, ht, (mem_strs h1 hj).2.2.2, by rw [ht]; rfl, hlt.1, hlt.2⟩

/-- **The vertex coupon of a shore and an index passes its check.** -/
theorem vnOK_frame (FO : F.FrameOK d) {sh : Bool} {n : ℕ} (hn : n < F.nV sh) :
    vnOK (F.parts.shapeWith ex) F.lay F.roles F.entRoles F.cpnRoles sh n = true := by
  have hv := FO.vn_ok sh n hn
  have hdec : vnDec F.roles (F.vnCp sh n) = (0, sh, [((F.vn sh n).2.2.1, true)], F.pos (.vdec sh n)) := by
    rw [vnDec, roles_decoders]
    exact F.decs_vdec hn
  simp only [vnOK, F.cpn_vn hn, hdec, Bool.and_eq_true, decide_eq_true_eq]
  have hxz := hv.2.2.1
  have hwd : wdim F.roles [((F.vn sh n).2.2.1, true)] = F.ldim (F.vn sh n).2.2.1 := by
    rw [wdim_roles, wd_single, F.dimL_of_lt hxz]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨F.vdecIdx_lt hn, trivial⟩, hv.1⟩, hv.2.1⟩, ?_⟩, ?_⟩, ?_⟩, slotSizeB_of ex mem_one rfl rfl⟩,
    slotSizeB_of ex mem_one rfl rfl⟩, ?_⟩
  · rw [show (F.vnCp sh n).2.2.1 = (F.vn sh n).1 from rfl, F.ent_str hv.1 hv.2.1]
    rfl
  · rw [hwd]; exact FO.ldim_pos _ hxz
  · rw [hwd]
    exact unitsAll_of ex (ldim_unit hxz).1
  · have hlt := termOK_lt hv.2.2.2.2
    have hm := mem_vns hn
    refine nfOK_frame ex FO (C := .vnCol sh n) (by simp [vnCp]) ?_ rfl hm.2.1 rfl ?_ (vn_unit hn)
    · intro a ha
      simp only [vnCp, vnW, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact FO.xs_lt sh _ hv.1 hv.2.1
      · exact hxz
    · intro t ht
      simp only [vnCp, List.mem_singleton] at ht
      exact ⟨_, _, ht, hm.2.2, by rw [ht]; rfl, hlt.1, hlt.2⟩

/-- **The vertex coupons cover the field pairs of the datum.** -/
theorem coverB_frame (FO : F.FrameOK d) (sh : Bool) : coverB F.lay F.cpnRoles d sh = true := by
  simp only [coverB, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  intro p hp
  by_cases hz : patZero ((shorePairs d sh).getD p (0, [])).2 = true
  · exact .inl hz
  · refine .inr fun g hg => ?_
    by_cases hm : 2 * (g + 1) % d.2.1 = ((shorePairs d sh).getD p (0, [])).1 % d.2.1
    · refine .inr ?_
      obtain ⟨n, hn, h1, h2⟩ := FO.vn_cover sh p hp (by simpa using hz) (g + 1) (by omega)
        (by rw [lay_N] at hg; omega) hm
      exact ⟨F.vnCp sh n, by rw [cpn_vns]; exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩, h1, h2⟩
    · exact .inl hm

/-- **The coupon roles pass their check** at the cyclic datum. -/
theorem cpnOK_frame (FO : F.FrameOK d) :
    cpnOK (F.parts.shapeWith ex) F.lay F.roles F.entRoles F.cpnRoles d = true := by
  have hN := FO.N_pos
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  unfold cpnOK
  refine band (band (band (band (band (entOK_frame ex FO) ?_) ?_) ?_) ?_) ?_
  · refine List.all_eq_true.2 fun sh _ => band (band (band (band ?_ ?_) ?_) (coverB_frame FO sh)) ?_
    · exact decide_eq_true (by rw [cpn_jns]; simp [lay_N])
    · refine List.all_eq_true.2 fun j hj => ?_
      rw [List.mem_range, lay_N] at hj
      exact jnOK_frame ex FO (by omega) (by omega)
    · refine List.all_eq_true.2 fun v hv => decide_eq_true ?_
      rw [cpn_vns, List.mem_map] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact (FO.vn_ok sh n (List.mem_range.1 hn)).2.2.2.1
    · refine List.all_eq_true.2 fun n hn => ?_
      rw [List.mem_range, length_cpn_vns] at hn
      exact vnOK_frame ex FO hn
  · refine decide_eq_true ?_
    rw [cpn_edgeNF, F.ent_str h1 hN, F.ent_str h1 hN]
    rfl
  · exact decide_eq_true rfl
  · rw [cpn_edgeNF]
    have hlt := termOK_lt FO.edge_term
    refine nfOK_frame ex FO (C := .edge) (by simp [edgeCp]) ?_ rfl mem_edge rfl ?_ edge_unit
    · intro a ha
      simp only [edgeCp, edgeW, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact FO.xs_lt true 1 h1 hN
      · exact FO.xs_lt false 1 h1 hN
    · intro t ht
      simp only [edgeCp, List.mem_singleton] at ht
      exact ⟨_, _, ht, mem_edgeJ, by rw [ht]; rfl, hlt.1, hlt.2⟩
  · exact decide_eq_true (by rw [lay_N]; exact FO.modDvd)

/-! ### The banks -/

/-- The shore of every bank current role is the shore of the current. -/
theorem bank_cur_fst {i : ℕ} (hi : i < F.nC) : (F.bankRoles.cur i).1 = (F.cur i).1 := by
  rw [F.bank_cur hi]; rfl

/-- The bank roles keep the data of each current. -/
theorem bank_cur_snd {i : ℕ} (hi : i < F.nC) : (F.bankRoles.cur i).2.1 = (F.cur i).2.1 := by
  rw [F.bank_cur hi]; rfl

/-- **The currents pass their check.** -/
theorem curOK_frame (FO : F.FrameOK d) {i : ℕ} (hi : i < F.nC) :
    curOK (F.parts.shapeWith ex) F.roles F.bankRoles (F.curRole i) = true := by
  have hd := FO.cur_dual i hi
  unfold curOK
  refine band (band (band (band (decide_eq_true ?_) (slotSizeB_of ex (mem_vac hi) rfl rfl)) (decide_eq_true ?_))
    (decide_eq_true ?_)) (decide_eq_true ?_)
  · show (F.cur i).2.1.1 < F.roles.letters.length
    rw [length_letters]
    exact FO.cur_lt i hi
  · show (F.cur i).2.2 < F.bankRoles.curs.length
    rw [length_bank_curs]
    exact hd.1
  · show (F.bankRoles.cur (F.cur i).2.2).1 = (F.cur i).1
    rw [F.bank_cur_fst hd.1]
    exact hd.2.1
  · show (F.bankRoles.cur (F.cur i).2.2).2.1 = ((F.cur i).2.1.1, !(F.cur i).2.1.2)
    rw [F.bank_cur_snd hd.1]
    exact hd.2.2

/-- Every listed bank current is the role of a current below `nC`. -/
theorem mem_bank_curs {m : BankCur} (h : m ∈ F.bankRoles.curs) : ∃ i < F.nC, m = F.curRole i := by
  rw [bank_curs, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, List.mem_range.1 hi, rfl⟩

/-- **The bank roles pass their check.** -/
theorem bankOK_frame (FO : F.FrameOK d) : bankOK (F.parts.shapeWith ex) F.lay F.roles F.bankRoles = true := by
  unfold bankOK
  refine band (band (band (band (band (band (band (band (rolesOK_frame ex FO) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine List.all_eq_true.2 fun m hm => ?_
    obtain ⟨i, hi, rfl⟩ := mem_bank_curs hm
    exact curOK_frame ex FO hi
  · refine List.all_eq_true.2 fun p hp => ?_
    rw [bank_prods, List.mem_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    have hp' := FO.prod_ok p (List.mem_range.1 hp)
    have hm := mem_prods (List.mem_range.1 hp)
    have e1 : F.bankRoles.cur (F.prod p).1 = F.curRole (F.prod p).1 := F.bank_cur hp'.1
    have e2 : F.bankRoles.cur (F.prod p).2.1 = F.curRole (F.prod p).2.1 := F.bank_cur hp'.2.1
    have e3 : F.bankRoles.cur (F.prod p).2.2 = F.curRole (F.prod p).2.2 := F.bank_cur hp'.2.2.1
    simp only [prodRole, e1, e2, e3, length_bank_curs]
    refine band (band (band (band (band (decide_eq_true hp'.1) (decide_eq_true hp'.2.1)) (decide_eq_true hp'.2.2.1))
      (decide_eq_true hp'.2.2.2)) (slotSizeB_of ex hm.1 rfl rfl)) (slotSizeB_of ex hm.2 rfl rfl)
  · refine List.all_eq_true.2 fun i hi => List.all_eq_true.2 fun j hj => ?_
    rw [List.mem_range, length_bank_curs] at hi hj
    by_cases hs : (F.bankRoles.cur i).1 = (F.bankRoles.cur j).1
    · refine bor_right (List.any_eq_true.2 ?_)
      rw [F.bank_cur_fst hi, F.bank_cur_fst hj] at hs
      obtain ⟨p, hp, h1, h2⟩ := FO.prod_cover i hi j hj hs
      exact ⟨F.prodRole p, by rw [bank_prods]; exact List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩,
        band (decide_eq_true h1) (decide_eq_true h2)⟩
    · exact bor_left (by simp [hs])
  · refine List.all_eq_true.2 fun t ht => ?_
    rw [bank_trans, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    have ht' := FO.trans_ok t (List.mem_range.1 ht)
    have hm := mem_trans (List.mem_range.1 ht)
    have e2 : F.bankRoles.cur (F.tr t).2.1 = F.curRole (F.tr t).2.1 := F.bank_cur ht'.2.1
    have e3 : F.bankRoles.cur (F.tr t).2.2 = F.curRole (F.tr t).2.2 := F.bank_cur ht'.2.2.1
    simp only [transRole, e2, e3, length_bank_curs, length_letters]
    refine band (band (band (band (band (decide_eq_true ht'.1) (decide_eq_true ht'.2.1)) (decide_eq_true ht'.2.2.1))
      (decide_eq_true ht'.2.2.2)) (slotSizeB_of ex hm.1 rfl rfl)) (slotSizeB_of ex hm.2 rfl rfl)
  · refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ => List.all_eq_true.2 fun i hi => ?_
    rw [List.mem_range, length_letters] at hx
    rw [List.mem_range, length_bank_curs] at hi
    obtain ⟨t, ht, h1, h2⟩ := FO.trans_cover x hx b i hi
    exact List.any_eq_true.2 ⟨F.transRole t, by rw [bank_trans]; exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩,
      band (decide_eq_true h1) (decide_eq_true h2)⟩
  · refine List.all_eq_true.2 fun r hr => ?_
    rw [bank_readers, List.mem_map] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have hi' := List.mem_range.1 hi
    have e1 : F.roles.decoders.getD (2 + i) default =
        (0, (F.cur i).1, [((F.cur i).2.1.1, !(F.cur i).2.1.2)], F.pos (.rdec i)) := by
      rw [roles_decoders]; exact F.decs_rdec hi'
    have e2 : F.bankRoles.cur i = F.curRole i := F.bank_cur hi'
    simp only [e1, e2, length_bank_curs]
    refine band (band (band (decide_eq_true hi') (decide_eq_true ?_)) (decide_eq_true rfl)) (decide_eq_true rfl)
    rw [roles_decoders, length_decs, nDec]
    omega
  · refine List.all_eq_true.2 fun i hi => List.any_eq_true.2 ⟨(i, 2 + i), ?_, decide_eq_true rfl⟩
    rw [List.mem_range, length_bank_curs] at hi
    rw [bank_readers]
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  · refine List.all_eq_true.2 fun sh _ => ?_
    rw [bank_cslot, bank_cinv]
    exact band (slotSizeB_of ex mem_one rfl rfl) (slotSizeB_of ex mem_one rfl rfl)

/-- A vacuum reference to currents of shore `sh` lies in the bank of that shore. -/
theorem vacInBank_vref {sh : Bool} {o : Option ℕ} (h : ∀ i, o = some i → i < F.nC ∧ (F.cur i).1 = sh) :
    vacInBank F.bankRoles sh (F.vref o) = true := by
  cases o with
  | none => rfl
  | some i =>
    obtain ⟨hi, hs⟩ := h i rfl
    simp only [vacInBank, vref, Option.map_some, Option.elim, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨F.curRole i, by rw [bank_curs]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, ⟨hs, rfl⟩, rfl⟩

/-- Both vacua of the term of a valid `v` lie in the bank. -/
theorem vacInBank_term {J : SlotName} {v : FTerm} (h : F.TermOK v) :
    (vacInBank F.bankRoles true (F.term J v).2.1 && vacInBank F.bankRoles false (F.term J v).2.2) = true := by
  rw [Bool.and_eq_true]
  exact ⟨vacInBank_vref h.1, vacInBank_vref h.2⟩

/-- **The coupons of the frame**: the junctions, the vertex coupons and the edge coupon, each with one term of a
well-formed frame term in its map slot. -/
theorem mem_cpn_all (FO : F.FrameOK d) {cp : NFCoupon} (h : cp ∈ F.cpnRoles.all) :
    ∃ J v, cp.2.2 = [F.term J v] ∧ F.TermOK v := by
  simp only [CpnRoles.all, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (((h | h) | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩) | rfl
  · rw [cpn_jns, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨_, _, rfl, FO.jn_term false (j + 1) (by omega) (by have := List.mem_range.1 hj; omega)⟩
  · rw [cpn_jns, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    exact ⟨_, _, rfl, FO.jn_term true (j + 1) (by omega) (by have := List.mem_range.1 hj; omega)⟩
  · rw [cpn_vns, List.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    exact ⟨_, _, rfl, (FO.vn_ok false n (List.mem_range.1 hn)).2.2.2.2⟩
  · rw [cpn_vns, List.mem_map] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    exact ⟨_, _, rfl, (FO.vn_ok true n (List.mem_range.1 hn)).2.2.2.2⟩
  · exact ⟨_, _, rfl, FO.edge_term⟩

/-- **The vacua of the coupons are vacua of currents of their banks.** -/
theorem vacBankB_frame (FO : F.FrameOK d) : vacBankB F.bankRoles F.cpnRoles = true := by
  simp only [vacBankB, List.all_eq_true]
  intro cp hcp t ht
  obtain ⟨J, v, hcp2, hv⟩ := mem_cpn_all FO hcp
  rw [hcp2, List.mem_singleton] at ht
  subst ht
  exact vacInBank_term hv

/-! ### The generators -/

/-- The Boolean membership test passes for every member of the list. -/
theorem memE_of_mem {α : Type} [DecidableEq α] {e : α} {l : List α} (h : e ∈ l) : memE e l = true := by
  simp only [memE, List.any_eq_true, decide_eq_true_eq]
  exact ⟨e, h, rfl⟩

/-- Every coupon generator is a category generator. -/
theorem mem_catGens_cpn {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.cpnGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or]

/-- Every vacuum generator is a category generator. -/
theorem mem_catGens_vac {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.vacGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or, or_true]

/-- Every product generator is a category generator. -/
theorem mem_catGens_prod {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.prodGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or, or_true]

/-- Every transfer generator is a category generator. -/
theorem mem_catGens_trans {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.transGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or, or_true]

/-- Every cup generator is a category generator. -/
theorem mem_catGens_cup {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.cupGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or, or_true]

/-- Every block generator is a category generator. -/
theorem mem_catGens_blk {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.blkGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, true_or, or_true]

/-- Every completion generator is a category generator. -/
theorem mem_catGens_compl {g : List ℕ × List ℕ × ℕ} (h : g ∈ F.complGens) : g ∈ F.catGens := by
  simp only [catGens, List.mem_append, h, or_true]

/-- **The old maps are listed generators and the cups are well formed.** -/
theorem ogOK_frame :
    ogOK (F.parts.shapeWith ex) F.roles F.pRoles F.bankRoles F.cpnRoles F.gRoles = true := by
  unfold ogOK
  refine band (band (band (band (band ?_ ?_) ?_) ?_) ?_) ?_
  · exact List.all_eq_true.2 fun cp hcp => List.all_eq_true.2 fun t ht =>
      memE_of_mem (mem_catGens_cpn (List.mem_flatMap.2 ⟨cp, hcp, List.mem_map.2 ⟨t, ht, rfl⟩⟩))
  · exact List.all_eq_true.2 fun m hm => memE_of_mem (mem_catGens_vac (List.mem_map.2 ⟨m, hm, rfl⟩))
  · exact List.all_eq_true.2 fun p hp => memE_of_mem (mem_catGens_prod (List.mem_map.2 ⟨p, hp, rfl⟩))
  · exact List.all_eq_true.2 fun t ht => memE_of_mem (mem_catGens_trans (List.mem_map.2 ⟨t, ht, rfl⟩))
  · exact decide_eq_true (by rw [length_gRoles, length_letters])
  · refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ => ?_
    rw [List.mem_range, length_letters] at hx
    have hd : F.roles.dim x = F.ldim x := F.roles_dim_of_lt hx
    refine band (band (memE_of_mem (mem_catGens_cup (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx,
      List.mem_map.2 ⟨b, by cases b <;> simp, rfl⟩⟩))) ?_) ?_
    · rw [F.cupSlot_eq hx b]; exact slotSizeB_of ex (mem_cup hx b) rfl rfl
    · rw [hd]; exact unitsAll_of ex (ldim_unit hx).2.1

/-- **The block maps are listed generators.** -/
theorem blocksGenB_frame : blocksGenB (F.parts.shapeWith ex) = true := by
  simp only [blocksGenB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    nrem_shape, catGens_shape]
  intro c hc l hl e he
  rw [F.eblk_shape ex (by omega) hl, List.mem_map] at he
  obtain ⟨k, hk, rfl⟩ := he
  exact ⟨rfl, _, mem_catGens_blk (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, List.mem_flatMap.2 ⟨l,
    List.mem_range.2 hl, List.mem_map.2 ⟨k, hk, rfl⟩⟩⟩), rfl⟩

/-! ### The pieces -/

/-- Every piece tag is of one of the listed kinds, with indices in range. -/
theorem mem_pieceTags {n : ℕ} {decs : List RoleDecoder} {t : PTag} (h : t ∈ pieceTags n decs) :
    ((t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 4) ∧ t.2.2.1 = 0) ∨ (t.1 = 2 ∧ t.2.2.1 < n) ∨
      (t.1 = 3 ∧ t.2.2.1 < decs.length ∧ t.2.1 = (decs.getD t.2.2.1 default).2.1) := by
  simp only [pieceTags, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at h
  rcases h with (⟨sh, -, h | h | h⟩ | ⟨sh, -, x, hx, b, -, rfl⟩) | ⟨j, hj, rfl⟩
  · subst h; exact .inl ⟨.inl rfl, rfl⟩
  · subst h; exact .inl ⟨.inr (.inl rfl), rfl⟩
  · subst h; exact .inl ⟨.inr (.inr rfl), rfl⟩
  · exact .inr (.inl ⟨rfl, hx⟩)
  · exact .inr (.inr ⟨rfl, hj, rfl⟩)

/-- The `i`-th piece tag of the frame is a listed piece tag. -/
theorem tag_mem {i : ℕ} (hi : i < F.nTag) : F.pRoles.tag i ∈ pieceTags F.nL F.decs := by
  rw [pRoles_tag, List.getD_eq_getElem _ _ (by rw [length_tags]; exact hi)]
  exact List.getElem_mem _

/-- The `i`-th piece of the frame is the shape of its tag. -/
theorem pieces_getD {i : ℕ} (hi : i < F.nTag) :
    F.pieces.getD i default = ((pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).1,
      (pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).2, F.pos (.piece i)) := by
  rw [pieces, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- The piece shape does not depend on the layout beyond its base. -/
theorem pieceShape_lay (t : PTag) : pieceShape F.lay F.roles F.pRoles t = pieceShape F.lay₀ F.roles F.pRoles t := rfl

/-- Under the frame checks every letter of a decoder word is a letter of the frame. -/
theorem dec_word_lt (FO : F.FrameOK d) {j : ℕ} (hj : j < F.decs.length) :
    ∀ a ∈ (F.decs.getD j default).2.2.1, a.1 < F.nL :=
  decs_letters FO (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)

/-- Under the frame checks the dimension of every decoder word is a unit dimension. -/
theorem dec_word_unit (FO : F.FrameOK d) {j : ℕ} (hj : j < F.decs.length) :
    F.wd (F.decs.getD j default).2.2.1 ∈ F.unitDims := by
  have hD : F.decs.getD j default ∈ F.decs := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  rcases F.mem_decs hD with h | h | ⟨i, hi, h⟩ | ⟨sh, n, hn, h⟩ <;> rw [h]
  · exact one_unit
  · exact one_unit
  · rw [wd_single, F.dimL_of_lt (FO.cur_lt i hi)]; exact (ldim_unit (FO.cur_lt i hi)).1
  · rw [wd_single, F.dimL_of_lt (FO.vn_ok sh n hn).2.2.1]; exact (ldim_unit (FO.vn_ok sh n hn).2.2.1).1

/-- **The piece roles pass their check.** -/
theorem pcOK_frame (FO : F.FrameOK d) : pcOK (F.parts.shapeWith ex) F.lay F.roles F.pRoles = true := by
  unfold pcOK
  refine band (band (band (band (band (band (band (band (band (rolesOK_frame ex FO) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact decide_eq_true (by rw [pRoles_kindR, lay_kinds]; simp)
  · exact decide_eq_true (by rw [pRoles_kindR, lay_kd_one, lay_P])
  · exact decide_eq_true (by simp [pRoles, pieceRoles, length_letters])
  · refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ => ?_
    rw [List.mem_range, length_letters] at hx
    rw [F.pRoles_rem hx b, nrem_shape, dim_shape, F.dims_letter hx b, F.roles_dim_of_lt hx]
    refine band (decide_eq_true ?_) (decide_eq_true rfl)
    simp only [pieceRem, nrem]
    cases b <;> simp <;> omega
  · exact decide_eq_true (by rw [show F.pRoles.2.2 = pieceTags F.nL F.decs from rfl, length_tags, lay_pieces,
      length_pieces])
  · refine List.all_eq_true.2 fun i hi => ?_
    rw [List.mem_range, lay_pieces, length_pieces] at hi
    have ht := tag_mem hi
    have hp : F.lay.pieces.getD i default = ((pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).1,
        (pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i)).2, F.pos (.piece i)) := by
      rw [lay_pieces]; exact F.pieces_getD hi
    rw [hp]
    refine band (band (band (decide_eq_true rfl) ?_) ?_) (slotSizeB_of ex (mem_piece hi) rfl rfl)
    · rcases mem_pieceTags ht with ⟨h0 | h0 | h0, -⟩ | ⟨h2, hx⟩ | ⟨h3, hj, hs⟩
      · simp [tagIdx, h0]
      · simp [tagIdx, h0]
      · simp [tagIdx, h0]
      · simp only [tagIdx, h2]; exact decide_eq_true (by rw [length_letters]; exact hx)
      · simp only [tagIdx, h3, roles_decoders]; exact band (decide_eq_true hj) (decide_eq_true hs.symm)
    · rcases mem_pieceTags ht with ⟨h0 | h0 | h0, -⟩ | ⟨h2, hx⟩ | ⟨h3, hj, -⟩
      · simp [tagUnits, h0]
      · simp [tagUnits, h0]
      · simp [tagUnits, h0]
      · simp only [tagUnits, h2, F.roles_dim_of_lt hx, lay_P, List.all_cons, List.all_nil,
          unitsAll_of ex (ldim_unit hx).2.2.1, unitsAll_of ex (ldim_unit hx).2.2.2.1,
          unitsAll_of ex (ldim_unit hx).2.2.2.2, Bool.and_self]
      · simp only [tagUnits, h3, roles_decoders, wdim_roles]
        exact unitsAll_of ex (dec_word_unit FO hj)
  · refine List.all_eq_true.2 fun sh _ => List.all_eq_true.2 fun f hf => ?_
    obtain ⟨t, ht, h1, h2⟩ := pieceTags_cover_copy F.nL F.decs sh f hf
    exact List.any_eq_true.2 ⟨t, ht, band (decide_eq_true h1) (decide_eq_true h2)⟩
  · refine List.all_eq_true.2 fun sh _ => List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b _ => ?_
    rw [List.mem_range, length_letters] at hx
    exact List.any_eq_true.2 ⟨_, pieceTags_cover_strip F.nL F.decs sh hx b, decide_eq_true rfl⟩
  · refine List.all_eq_true.2 fun j hj => ?_
    rw [List.mem_range, roles_decoders] at hj
    rw [roles_decoders]
    exact List.any_eq_true.2 ⟨_, pieceTags_cover_dec F.nL F.decs hj, decide_eq_true rfl⟩

/-! ### The integer data -/

/-- The two kind codes pass the slot check. -/
theorem slotB_kind {k : ℕ} (hk : k < 2) : slotB (F.parts.shapeWith ex) F.lay (2 * k) = true := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [slotB, h1, h2, ↓reduceIte, lay_kinds, List.length_cons, List.length_nil, decide_eq_true_eq]
  omega

/-- Every remainder code passes the slot check. -/
theorem slotB_rem {r : ℕ} (hr : r < F.nrem) : slotB (F.parts.shapeWith ex) F.lay (2 * r + 1) = true := by
  have h1 : (2 * r + 1) % 2 = 1 := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  simp only [slotB, h1, h2, one_ne_zero, ↓reduceIte, decide_eq_true_eq, nrem_shape]
  exact hr

/-- The size of each kind code is `q`. -/
theorem slotSz_kind {k : ℕ} (hk : k < 2) : slotSz (F.parts.shapeWith ex) F.lay (2 * k) = F.q := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [slotSz, h1, h2, ↓reduceIte]
  interval_cases k <;> rfl

/-- The size of the remainder code of an oriented letter is the letter dimension. -/
theorem slotSz_rem {x : ℕ} (hx : x < F.nL) (b : Bool) :
    slotSz (F.parts.shapeWith ex) F.lay (2 * pieceRem F.nN (x, b) + 1) = F.ldim x := by
  have h1 : (2 * pieceRem F.nN (x, b) + 1) % 2 = 1 := by omega
  have h2 : (2 * pieceRem F.nN (x, b) + 1) / 2 = pieceRem F.nN (x, b) := by omega
  simp only [slotSz, h1, h2, one_ne_zero, ↓reduceIte, dim_shape]
  exact F.dims_letter hx b

/-- The remainder of every piece letter is below the number of remainders. -/
theorem pieceRem_lt {x : ℕ} (hx : x < F.nL) (b : Bool) : pieceRem F.nN (x, b) < F.nrem := by
  simp only [pieceRem, nrem]
  cases b <;> simp <;> omega

/-- The kind of each shore is below two. -/
theorem kind_lt (sh : Bool) : F.pRoles.kind F.lay₀ sh < 2 := by
  cases sh
  · show F.lay₀.mk < 2
    exact Nat.zero_lt_two
  · show F.pRoles.1 < 2
    rw [pRoles_kindR]
    exact Nat.one_lt_two

/-- The dimension of each kind is `q`. -/
theorem lay_kd_lt {k : ℕ} (hk : k < 2) : F.lay.kd k = F.q := by
  interval_cases k <;> rfl

/-- The parent size of each kind is `q`. -/
theorem parSz_succ {k : ℕ} (hk : k < 2) : parSz F.lay (k + 1) = F.q := by
  simp only [parSz, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  exact lay_kd_lt hk

/-- Each kind is a valid parent. -/
theorem parent_ok {k : ℕ} (hk : k < 2) :
    (decide (k + 1 = 0) || decide (k + 1 - 1 < F.lay.kinds.length)) = true :=
  bor_right (decide_eq_true (by rw [Nat.add_sub_cancel, lay_kinds]; simpa using hk))

/-- A piece slot of matching size with valid parent and slots passes the piece check. -/
theorem pieceB_of {i : ℕ} (hi : i < F.nTag) {par : ℕ} {sl : List ℕ}
    (hpar : (decide (par = 0) || decide (par - 1 < F.lay.kinds.length)) = true)
    (hsl : sl.all (slotB (F.parts.shapeWith ex) F.lay) = true)
    (hrows : (F.szOf (.piece i)).1 = sigSz (F.parts.shapeWith ex) F.lay sl)
    (hcols : (F.szOf (.piece i)).2 = parSz F.lay par) :
    pieceB (F.parts.shapeWith ex) F.lay (par, sl, F.pos (.piece i)) = true := by
  have hm := mem_piece hi
  unfold pieceB pslot
  rw [F.rows_pos ex hm, F.cols_pos ex hm]
  exact band (band (band (band hpar hsl) (decide_eq_true (F.pos_lt ex hm))) (decide_eq_true hrows))
    (decide_eq_true hcols)

/-- Every copy piece passes the piece check. -/
theorem pieceB_copy {i k : ℕ} (hi : i < F.nTag) (hk : k < 2) (h0 : (F.pRoles.tag i).1 = 0) :
    pieceB (F.parts.shapeWith ex) F.lay (k + 1, [2 * k, 2 * k], F.pos (.piece i)) = true := by
  refine pieceB_of ex hi (parent_ok hk) ?_ ?_ ?_
  · simp only [List.all_cons, List.all_nil, slotB_kind ex hk, Bool.and_self]
  · simp only [szOf, tagSize, h0, lay_P, sigSz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      slotSz_kind ex hk, mul_one]
  · simp only [szOf, tagSize, h0, lay_P]
    exact (parSz_succ hk).symm

/-- Every unit piece passes the piece check. -/
theorem pieceB_unit {i k : ℕ} (hi : i < F.nTag) (hk : k < 2) (h0 : (F.pRoles.tag i).1 = 1) :
    pieceB (F.parts.shapeWith ex) F.lay (k + 1, [], F.pos (.piece i)) = true := by
  refine pieceB_of ex hi (parent_ok hk) rfl ?_ ?_
  · simp only [szOf, tagSize, h0, sigSz, List.map_nil, List.prod_nil]
  · simp only [szOf, tagSize, h0, lay_P]
    exact (parSz_succ hk).symm

/-- Every counit piece passes the piece check. -/
theorem pieceB_counit {i k : ℕ} (hi : i < F.nTag) (hk : k < 2) (h0 : (F.pRoles.tag i).1 = 4) :
    pieceB (F.parts.shapeWith ex) F.lay (0, [2 * k], F.pos (.piece i)) = true := by
  refine pieceB_of ex hi (bor_left (decide_eq_true rfl)) ?_ ?_ ?_
  · simp only [List.all_cons, List.all_nil, slotB_kind ex hk, Bool.and_self]
  · simp only [szOf, tagSize, h0, lay_P, sigSz, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      slotSz_kind ex hk, mul_one]
  · simp only [szOf, tagSize, h0]
    rfl

/-- Every strip piece passes the piece check. -/
theorem pieceB_strip {i k x : ℕ} (hi : i < F.nTag) (hk : k < 2) (h2 : (F.pRoles.tag i).1 = 2)
    (hx : (F.pRoles.tag i).2.2.1 = x) (hxL : x < F.nL) (b : Bool) :
    pieceB (F.parts.shapeWith ex) F.lay (k + 1, [2 * pieceRem F.nN (x, !b) + 1, 2 * k, 2 * pieceRem F.nN (x, b) + 1],
      F.pos (.piece i)) = true := by
  refine pieceB_of ex hi (parent_ok hk) ?_ ?_ ?_
  · simp only [List.all_cons, List.all_nil, slotB_kind ex hk, slotB_rem ex (pieceRem_lt hxL _), Bool.and_self]
  · simp only [szOf, tagSize, h2, hx, lay_P, F.roles_dim_of_lt hxL, sigSz, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, slotSz_kind ex hk, slotSz_rem ex hxL, mul_one, mul_assoc]
  · simp only [szOf, tagSize, h2, lay_P]
    exact (parSz_succ hk).symm

/-- Every decoder piece passes the piece check. -/
theorem pieceB_dec (FO : F.FrameOK d) {i k j : ℕ} (hi : i < F.nTag) (hk : k < 2) (h3 : (F.pRoles.tag i).1 = 3)
    (hjt : (F.pRoles.tag i).2.2.1 = j) (hj : j < F.decs.length) :
    pieceB (F.parts.shapeWith ex) F.lay (k + 1, (F.decs.getD j default).2.2.1.map fun a => 2 * F.pRoles.rem a + 1,
      F.pos (.piece i)) = true := by
  have hal := dec_word_lt FO hj
  refine pieceB_of ex hi (parent_ok hk) ?_ ?_ ?_
  · refine List.all_eq_true.2 fun c hc => ?_
    rw [List.mem_map] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    rw [show a = (a.1, a.2) from rfl, F.pRoles_rem (hal a ha)]
    exact slotB_rem ex (pieceRem_lt (hal a ha) _)
  · have hz : (F.szOf (.piece i)).1 = F.wd (F.decs.getD j default).2.2.1 := by
      show (tagSize F.lay F.roles (F.pRoles.tag i)).1 = _
      simp only [tagSize, h3]
      rw [hjt, roles_decoders, wdim_roles]
    rw [hz]
    unfold sigSz wd dimsOf
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [Function.comp_apply, show a = (a.1, a.2) from rfl, F.pRoles_rem (hal a ha), slotSz_rem ex (hal a ha),
      F.dimL_of_lt (hal a ha)]
  · simp only [szOf, tagSize, h3, lay_P]
    exact (parSz_succ hk).symm

/-- **The pieces of the frame pass the checks of the layout.** -/
theorem pieceB_frame (FO : F.FrameOK d) {p : ℕ × List ℕ × ℕ} (hp : p ∈ F.lay.pieces) :
    pieceB (F.parts.shapeWith ex) F.lay p = true := by
  rw [lay_pieces, pieces, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  have hi' := List.mem_range.1 hi
  have ht := tag_mem hi'
  have hk := kind_lt (F := F) (F.pRoles.tag i).2.1
  rcases mem_pieceTags ht with ⟨h0 | h0 | h0, -⟩ | ⟨h2, hx⟩ | ⟨h3, hj, -⟩
  · have hs : pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i) =
        (F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1 + 1,
          [2 * F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1, 2 * F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1]) := by
      simp only [pieceShape, h0]
    rw [hs]
    exact pieceB_copy ex hi' hk h0
  · have hs : pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i) =
        (F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1 + 1, []) := by
      simp only [pieceShape, h0]
    rw [hs]
    exact pieceB_unit ex hi' hk h0
  · have hs : pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i) =
        (0, [2 * F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1]) := by
      simp only [pieceShape, h0]
    rw [hs]
    exact pieceB_counit ex hi' hk h0
  · have hs : pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i) =
        (F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1 + 1,
          [2 * pieceRem F.nN ((F.pRoles.tag i).2.2.1, !(F.pRoles.tag i).2.2.2) + 1,
            2 * F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1,
            2 * pieceRem F.nN ((F.pRoles.tag i).2.2.1, (F.pRoles.tag i).2.2.2) + 1]) := by
      simp only [pieceShape, h2, F.pRoles_rem hx]
    rw [hs]
    exact pieceB_strip ex hi' hk h2 rfl hx _
  · have hs : pieceShape F.lay₀ F.roles F.pRoles (F.pRoles.tag i) =
        (F.pRoles.kind F.lay₀ (F.pRoles.tag i).2.1 + 1,
          (F.decs.getD (F.pRoles.tag i).2.2.1 default).2.2.1.map fun a => 2 * F.pRoles.rem a + 1) := by
      simp only [pieceShape, h3, roles_decoders]
    rw [hs]
    exact pieceB_dec ex FO hi' hk h3 rfl hj

/-- **The integer data of the frame pass the checks of the layout.** -/
theorem evenCore_frame (FO : F.FrameOK d) : evenCore (F.parts.shapeWith ex) F.lay = true := by
  unfold evenCore
  refine band (band (band (band ?_ ?_) ?_) ?_) rfl
  · unfold layB
    refine band (band (band (decide_eq_true rfl) (decide_eq_true rfl)) (decide_eq_true ?_))
      (List.all_eq_true.2 fun p hp => pieceB_frame ex FO hp)
    rw [lay_mk, lay_kinds]
    simp
  · unfold namesB
    refine band (band (decide_eq_true ?_) (List.all_eq_true.2 fun r hr => List.all_eq_true.2 fun b hb =>
      List.all_eq_true.2 fun x hx => decide_eq_true ?_)) (List.all_eq_true.2 fun l hl =>
        List.all_eq_true.2 fun x hx => decide_eq_true ?_)
    · rw [lay_nN, nrem_shape, nrem]; omega
    · rw [eblocks_shape, eblocks, List.mem_map] at hr
      obtain ⟨c, hc, rfl⟩ := hr
      rw [List.mem_map] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact FO.bcode_le c (by have := List.mem_range.1 hc; omega) l (List.mem_range.1 hl) k (List.mem_range.1 hk)
    · rw [List.mem_range, lay_nN] at hl
      rw [F.eblk_shape ex (by omega) (by rw [nrem]; omega), List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact FO.bcode_unit l hl k (List.mem_range.1 hk)
  · unfold actB
    refine List.all_eq_true.2 fun c hc => ?_
    rw [List.mem_range, dims_shape] at hc
    unfold actAtB
    rw [F.actLIdx_shape ex (by omega), F.actRIdx_shape ex (by omega), F.cdim_shape]
    have hm := mem_act (F := F) (by omega : c ≤ F.dims.length)
    exact band (band (band (decide_eq_true (F.pos_lt ex hm)) (decide_eq_true (F.mats_getD_pos ex hm)))
      (decide_eq_true (F.pos_lt ex hm))) (decide_eq_true (F.mats_getD_pos ex hm))
  · unfold sizeB
    refine band (decide_eq_true ?_) (decide_eq_true FO.N_pos)
    rw [lay_q]
    exact FO.replica

/-- **The cyclic datum has the labels of the replica base.** -/
theorem cycB_frame (FO : F.FrameOK d) : cycB (some d) F.lay = true := by
  simp only [cycB, Option.elim, lay_q]
  exact decide_eq_true FO.labels

end CertFrame

end SymPlGH.Decision.Even.Exist
