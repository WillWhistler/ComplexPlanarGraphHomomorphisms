module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelSteps
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# The codes of the markers of the steps of the entrance with forms

The markers of an expression carry the codes of their legs (`codesAt`). The expansion of each node that a step of the
entrance writes has markers of distinct codes, each the code of a leg of a box written by the steps from a given node
on (`CodesIn`, `MarkIs`): a box carries the codes of its own legs, a rotation, a closing and a fixed scalar keep the
codes, and a juxtaposition of two nodes whose boxes were written one after the other joins their codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

section Codes

variable {n : ℕ} {S : CouponSignature n}

/-- The code of a marker leaf. -/
def mcode (e : ℕ × CExpr S) : Option ℕ :=
  match e.2 with
  | .table l s t => if s.2 && t.2 && s == t then some l else none
  | _ => none

/-- **The codes of the markers of an expression** whose leaves are numbered from `o`. -/
def codesAt (c : CExpr S) (o : ℕ) : List ℕ := (leavesFrom c o).filterMap mcode

theorem codesAt_offset (c : CExpr S) (o : ℕ) : codesAt c o = codesAt c 0 := by
  unfold codesAt
  rw [leavesFrom_offset c o, List.filterMap_map]
  rfl

theorem codesAt_comp (f g : CExpr S) (o : ℕ) : codesAt (.comp f g) o = codesAt f 0 ++ codesAt g 0 := by
  rw [← codesAt_offset f o, ← codesAt_offset g (o + leafCount f)]
  simp [codesAt, leavesFrom, List.filterMap_append]

theorem codesAt_tensor (f g : CExpr S) (o : ℕ) : codesAt (.tensor f g) o = codesAt f 0 ++ codesAt g 0 := by
  rw [← codesAt_offset f o, ← codesAt_offset g (o + leafCount f)]
  simp [codesAt, leavesFrom, List.filterMap_append]

theorem codesAt_identity (w : ℕ × Bool) (o : ℕ) : codesAt (CExpr.identity (S := S) w) o = [] := by
  simp [codesAt, leavesFrom, mcode]

theorem codesAt_cup (w : ℕ × Bool) (o : ℕ) : codesAt (CExpr.cup (S := S) w) o = [] := by
  simp [codesAt, leavesFrom, mcode]

theorem codesAt_cap (w : ℕ × Bool) (o : ℕ) : codesAt (CExpr.cap (S := S) w) o = [] := by
  simp [codesAt, leavesFrom, mcode]

theorem codesAt_occ (k : Fin S.coupons) (o : ℕ) : codesAt (CExpr.occ (S := S) k) o = [] := by
  simp [codesAt, leavesFrom, mcode]

theorem markers_codes (c : CExpr S) : (markers c).map (fun e => e.2.1) = codesAt c 0 := by
  unfold markers codesAt
  rw [List.map_filterMap]
  apply List.filterMap_congr rfl
  rintro ⟨o, d⟩ _
  cases d with
  | table l s' t =>
    by_cases h : (s'.2 && t.2 && s' == t) = true
    · simp only [mcode, h, if_true, Option.map_some]
    · simp only [mcode, h, if_false, Option.map_none, Bool.false_eq_true]
  | _ => rfl

end Codes

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {L : ℕ → Option (List Item × List Item)}

theorem codesAt_idPorts (ws : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ), codesAt (Cat.idPorts ws ps) o = []
  | [], o => codesAt_identity _ _
  | [w], o => codesAt_identity _ _
  | w :: v :: ps, o => by
    simp only [PlusCatalogue.idPorts]
    rw [codesAt_tensor, codesAt_identity, codesAt_idPorts ws (v :: ps)]; rfl

theorem codesAt_readsAt (ws : WordProgram) (i : ℕ) : ∀ (off : ℕ) (v : Word) (o : ℕ),
    codesAt (Cat.readsAt ws (Cat.legTag ws i 0) off v) o = (List.range v.length).map fun j => legCode i 0 (off + j)
  | off, [], o => codesAt_identity _ _
  | off, a :: v, o => by
    simp only [PlusCatalogue.readsAt]
    rw [codesAt_tensor, codesAt_readsAt ws i (off + 1) v 0]
    simp only [codesAt, leavesFrom, PlusCatalogue.legTag, List.filterMap_cons, mcode, Bool.and_self, beq_self_eq_true,
      if_true, List.filterMap_nil, List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
      List.map_map, List.singleton_append]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [Nat.add_assoc, Nat.add_comm 1 j]

theorem legCode_inj {i j o i' j' o' : ℕ} (h : legCode i j o = legCode i' j' o') : i = i' ∧ j = j' ∧ o = o' := by
  have := congrArg legOfCode h
  simp only [legOfCode_legCode, Prod.mk.injEq] at this
  exact this

variable (Cat) in
/-- **The codes of an expansion are distinct codes of legs of boxes** written at the nodes `lo, …, hi`. -/
def CodesIn (r : Record) (c : CExpr P.R.signature) (lo hi : ℕ) : Prop :=
  (codesAt c 0).Nodup ∧ ∀ l ∈ codesAt c 0, ∃ i t g j, lo ≤ i ∧ i ≤ hi ∧ r.exprs[i]? = some (ENode.fixed t [] g) ∧
    j < (Cat.flatW (legWord r.program g)).length ∧ l = legCode i 0 j

theorem CodesIn.mono {r r' : Record} (h : Extends r r') {c : CExpr P.R.signature} {lo hi lo' hi' : ℕ}
    (hc : CodesIn Cat r c lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : CodesIn Cat r' c lo' hi' := by
  refine ⟨hc.1, fun l hl => ?_⟩
  obtain ⟨i, t, g, j, hlo, hhi, hi, hj, rfl⟩ := hc.2 l hl
  obtain ⟨es, rfl⟩ := h
  refine ⟨i, t, g, j, by omega, by omega, ?_, by rw [Record.pushExprs_program]; exact hj, rfl⟩
  rw [Record.pushExprs_exprs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi

theorem CodesIn.same {r : Record} {c d : CExpr P.R.signature} {lo hi : ℕ} (hc : CodesIn Cat r c lo hi)
    (e : codesAt d 0 = codesAt c 0) : CodesIn Cat r d lo hi := by
  unfold CodesIn; rw [e]; exact hc

theorem CodesIn.tensor {r : Record} {x y : CExpr P.R.signature} {lo₁ hi₁ lo₂ hi₂ : ℕ} (hx : CodesIn Cat r x lo₁ hi₁)
    (hy : CodesIn Cat r y lo₂ hi₂) (h1 : lo₁ ≤ hi₁) (h2 : lo₂ ≤ hi₂) (h12 : hi₁ < lo₂) : CodesIn Cat r (.tensor x y) lo₁ hi₂ := by
  unfold CodesIn
  rw [codesAt_tensor]
  refine ⟨List.nodup_append.mpr ⟨hx.1, hy.1, fun a ha b hb hab => ?_⟩, fun l hl => ?_⟩
  · subst hab
    obtain ⟨i, t, g, j, -, hhi, -, -, rfl⟩ := hx.2 a ha
    obtain ⟨i', t', g', j', hlo', -, -, -, he⟩ := hy.2 _ hb
    have := (legCode_inj he).1
    omega
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨i, t, g, j, hlo, hhi, h1, h2, rfl⟩ := hx.2 l hl
      exact ⟨i, t, g, j, hlo, by omega, h1, h2, rfl⟩
    · obtain ⟨i, t, g, j, hlo, hhi, h1, h2, rfl⟩ := hy.2 l hl
      exact ⟨i, t, g, j, by omega, hhi, h1, h2, rfl⟩

variable (Cat K L) in
/-- **The expansion of a node carries the codes of boxes written from the node `lo` on.** -/
def MarkIs (r : Record) (i lo : ℕ) : Prop := ∀ c, EL Cat K L r i = some c → CodesIn Cat r c lo i

theorem MarkIs.ext {r r' : Record} (h : Extends r r') {i lo : ℕ} (hi : i < r.exprs.length) (hm : MarkIs Cat K L r i lo) :
    MarkIs Cat K L r' i lo := by
  intro c hc
  obtain ⟨es, rfl⟩ := h
  rw [EL_push_lt r es hi] at hc
  exact (hm c hc).mono ⟨es, rfl⟩ le_rfl le_rfl

theorem MarkIs.lower {r : Record} {i lo lo' : ℕ} (hm : MarkIs Cat K L r i lo) (h : lo' ≤ lo) : MarkIs Cat K L r i lo' :=
  fun c hc => (hm c hc).mono (Extends.refl r) h le_rfl

/-! ## The steps -/

section Steps

variable (banks : List ℕ) (base₀ : ℕ)

theorem boxStep_mark (R Lo : Option ℕ) (tag t : ℕ) (g : List ℕ) (r : Record)
    (hk : (Cat.fixed t (legWord r.program []) (legWord r.program g)).isSome) :
    MarkIs Cat K L (boxStep banks base₀ R Lo tag t g r).1 (boxStep banks base₀ R Lo tag t g r).2.node r.exprs.length := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hk
  intro c hc
  have e1 : (boxStep banks base₀ R Lo tag t g r).1 =
      r.pushExprs ([.fixedMap tag (bankNodes banks base₀ R Lo) g] ++ .fixed t [] g :: []) := rfl
  have e2 : (boxStep banks base₀ R Lo tag t g r).2.node =
      r.exprs.length + [ENode.fixedMap tag (bankNodes banks base₀ R Lo) g].length := rfl
  rw [e1, e2, EL_push_mid, nodePlus_box K L _ _ t g k hk] at hc
  simp only [List.length_singleton, Option.some.injEq] at hc
  subst hc
  rw [e1, e2]
  simp only [List.length_singleton]
  unfold CodesIn
  have ec : codesAt (Cat.wrapOcc r.program (Cat.legTag r.program (r.exprs.length + 1) 0) k []
      (Cat.flatW (legWord r.program g))) 0 =
      (List.range (Cat.flatW (legWord r.program g)).length).map fun j => legCode (r.exprs.length + 1) 0 j := by
    simp only [PlusCatalogue.wrapOcc]
    rw [codesAt_comp, codesAt_readsAt, codesAt_comp, codesAt_occ, codesAt_readsAt]
    simp
  rw [ec]
  refine ⟨List.Nodup.map (fun a b h => (legCode_inj h).2.2) List.nodup_range, fun l hl => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  refine ⟨r.exprs.length + 1, t, g, j, by omega, le_rfl, ?_, by rw [Record.pushExprs_program]; exact List.mem_range.mp hj,
    rfl⟩
  rw [Record.pushExprs_exprs]; simp

theorem cupStep_mark (p : ℕ) (r : Record) :
    MarkIs Cat K L (cupStep p r).1 (cupStep p r).2.node r.exprs.length := by
  intro c hc
  have e1 : (cupStep p r).1 = r.pushExprs ([.cup p] ++ .cup p :: []) := rfl
  have e2 : (cupStep p r).2.node = r.exprs.length + [ENode.cup p].length := rfl
  rw [e1, e2, EL_push_mid, nodePlus_cup] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  exact ⟨by rw [codesAt_cup]; exact List.nodup_nil, fun l hl => by rw [codesAt_cup] at hl; simp at hl⟩

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem rotStep_mark (p : ℕ) {rf : Record × BVForm} {q : ℕ} {b : Bool} {rest : List Item} {lo : ℕ}
    (hn : NodeIs Cat K L rf.1 rf.2.node (Item.node q b :: rest)) (hm : MarkIs Cat K L rf.1 rf.2.node lo)
    (hA : Agree K L (rotStep ops p 1 rf).1) :
    MarkIs Cat K L (rotStep ops p 1 rf).1 (rotStep ops p 1 rf).2.node lo := by
  intro c hc
  obtain ⟨hi, hl, ho, x, hx, -⟩ := hn
  set a : List ENode := [rotSideNode ops true (rf.1.program.word p) p rf.2.right,
    rotSideNode ops false (rf.1.program.word p) p rf.2.left, .rotMap rf.1.exprs.length (rf.1.exprs.length + 1) rf.2.map 1,
    .scalar (ops.rotConst rf.2.right rf.2.left (rf.1.program.word p)) (rf.1.exprs.length + 2)]
  have e1 : (rotStep ops p 1 rf).1 = rf.1.pushExprs (a ++ ENode.rotate rf.2.node 1 :: []) := rfl
  have e2 : (rotStep ops p 1 rf).2.node = rf.1.exprs.length + a.length := rfl
  have hw : (rf.1.program.word q).length = 1 := by
    have := ho (Item.node q b) (by simp); cases b <;> simpa [Item.word, WordNode.dualWord] using this
  have hL : L rf.2.node = some ([], Item.node q b :: rest) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hi, hl]
  rw [e1, e2, EL_push_mid, nodePlus_rotate K L _ _ rf.2.node (by rw [EL_push_lt _ _ hi]; exact hx) hL hw] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  refine ((hm x hx).mono (⟨_, e1⟩) le_rfl (by rw [e2]; omega)).same ?_
  simp [rotExpr, closeExpr, codesAt_comp, codesAt_tensor, codesAt_cup, codesAt_cap, codesAt_idPorts, codesAt_identity]

theorem scalarStep_mark (c : ℕ) {rf : Record × BVForm} {lo : ℕ} (hi : rf.2.node < rf.1.exprs.length)
    (hm : MarkIs Cat K L rf.1 rf.2.node lo) :
    MarkIs Cat K L (scalarStep c rf).1 (scalarStep c rf).2.node lo := by
  intro x hx
  have e1 : (scalarStep c rf).1 = rf.1.pushExprs ([.scalar c rf.2.map] ++ ENode.scalar c rf.2.node :: []) := rfl
  have e2 : (scalarStep c rf).2.node = rf.1.exprs.length + [ENode.scalar c rf.2.map].length := rfl
  rw [e1, e2, EL_push_mid, nodePlus_scalar, EL_push_lt _ _ hi] at hx
  exact (hm x hx).mono ⟨_, e1⟩ le_rfl (by rw [e2]; omega)

theorem juxtStep_mark (f₁ : BVForm) {rf : Record × BVForm} {lo₁ lo₂ : ℕ}
    (hi₁ : f₁.node < rf.1.exprs.length) (hi₂ : rf.2.node < rf.1.exprs.length)
    (hx₁ : ∃ x₁, EL Cat K L rf.1 f₁.node = some x₁) (hx₂ : ∃ x₂, EL Cat K L rf.1 rf.2.node = some x₂)
    (h₁ : MarkIs Cat K L rf.1 f₁.node lo₁) (h₂ : MarkIs Cat K L rf.1 rf.2.node lo₂) (hl₁ : lo₁ ≤ f₁.node)
    (hl₂ : lo₂ ≤ rf.2.node) (h12 : f₁.node < lo₂) :
    MarkIs Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node lo₁ := by
  intro c hc
  obtain ⟨x₁, hx₁⟩ := hx₁
  obtain ⟨x₂, hx₂⟩ := hx₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2, EL_push_mid, nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁)
    (by rw [EL_push_lt _ _ hi₂]; exact hx₂)] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  exact ((h₁ x₁ hx₁).tensor (h₂ x₂ hx₂) hl₁ hl₂ h12).mono ⟨_, e1⟩ le_rfl (by rw [e2]; omega)

theorem juxtCup_mark (f₁ : BVForm) {rf : Record × BVForm} {lo₁ : ℕ} {p : ℕ}
    (hi₁ : f₁.node < rf.1.exprs.length) (hx₁ : ∃ x₁, EL Cat K L rf.1 f₁.node = some x₁)
    (h₁ : MarkIs Cat K L rf.1 f₁.node lo₁) (h₂ : CupIs Cat K L rf.1 rf.2.node p) :
    MarkIs Cat K L (juxtStep banks base₀ ops f₁ rf).1 (juxtStep banks base₀ ops f₁ rf).2.node lo₁ := by
  intro c hc
  obtain ⟨x₁, hx₁⟩ := hx₁
  obtain ⟨hi₂, -, -, -, hx₂⟩ := h₂
  obtain ⟨e1, e2⟩ := juxtStep_eq banks base₀ ops f₁ rf
  rw [e1, e2, EL_push_mid, nodePlus_juxt K L _ _ _ _ (by rw [EL_push_lt _ _ hi₁]; exact hx₁)
    (by rw [EL_push_lt _ _ hi₂]; exact hx₂)] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  refine ((h₁ x₁ hx₁).mono ⟨_, e1⟩ le_rfl (by rw [e2]; omega)).same ?_
  simp [codesAt_tensor, codesAt_cup]

theorem closeStep_mark (i p : ℕ) {rf : Record × BVForm} {c1 d1 d2 : List Item} {lo : ℕ}
    (hn : NodeIs Cat K L rf.1 rf.2.node (c1 ++ d1 ++ d2)) (hm : MarkIs Cat K L rf.1 rf.2.node lo)
    (hA : Agree K L (closeStep i p rf).1) (hi : i = c1.length)
    (hd1 : itemsWord rf.1.program d1 = rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)) :
    MarkIs Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node lo := by
  intro c hc
  obtain ⟨hj, hl, ho, x, hx, -⟩ := hn
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hod : OneLetter rf.1.program (d1 ++ d2) := fun it h => ho it (by
    rcases List.mem_append.mp h with h | h <;> simp [h])
  have hod1 : OneLetter rf.1.program d1 := fun it h => ho it (by simp [h])
  have hld1 : d1.length = 2 * (rf.1.program.word p).length := by
    rw [← length_itemsWord_ones _ d1 hod1, hd1, List.length_append, length_dualWord']; ring
  have hc' : splitItems rf.1.program i (c1 ++ d1 ++ d2) = some (c1, d1 ++ d2) := by
    rw [splitItems_ones _ i _ ho (by simp; omega), hi, List.append_assoc, List.take_left, List.drop_left]
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) (d1 ++ d2) = some (d1, d2) := by
    rw [splitItems_ones _ _ _ hod (by simp; omega), ← hld1, List.take_left, List.drop_left]
  have hL : L rf.2.node = some ([], c1 ++ d1 ++ d2) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  rw [e1, e2, EL_push_mid, nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc' hd] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  refine ((hm x hx).mono ⟨_, e1⟩ le_rfl (by rw [e2]; omega)).same ?_
  simp [rotExpr, closeExpr, codesAt_comp, codesAt_tensor, codesAt_cup, codesAt_cap, codesAt_idPorts, codesAt_identity]

theorem closeCup_mark (i p : ℕ) {rf : Record × BVForm} {l₀ : List Item} {it : Item} {p' lo : ℕ}
    (hn : JCIs Cat K L rf.1 rf.2.node (l₀ ++ [it]) p') (hm : MarkIs Cat K L rf.1 rf.2.node lo)
    (hA : Agree K L (closeStep i p rf).1) (hi : i = l₀.length)
    (hd1 : itemsWord rf.1.program [it, Item.node p' false] =
      rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)) :
    MarkIs Cat K L (closeStep i p rf).1 (closeStep i p rf).2.node lo := by
  intro c hc
  obtain ⟨hj, hl, ho, hp', hw', x, hx, -⟩ := hn
  have e1 : (closeStep i p rf).1 = rf.1.pushExprs ([.close rf.2.map i p] ++ ENode.close rf.2.node i p :: []) := rfl
  have e2 : (closeStep i p rf).2.node = rf.1.exprs.length + [ENode.close rf.2.map i p].length := rfl
  have hwt : (it.word rf.1.program).length = 1 := ho it (by simp)
  have hwp : (rf.1.program.word p).length = 1 := by
    have h2 : (itemsWord rf.1.program [it, Item.node p' false]).length = 2 := by
      simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, hwt]
      simp [Item.word, hw']
    have h3 : (rf.1.program.word p ++ WordNode.dualWord (rf.1.program.word p)).length =
        2 * (rf.1.program.word p).length := by
      simp [length_dualWord']; ring
    rw [hd1, h3] at h2
    omega
  have hall : OneLetter rf.1.program (l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) := by
    intro j hj
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (hj | hj) | hj | hj
    · exact ho j (by simp [hj])
    · subst hj; exact hwt
    · subst hj; simpa [Item.word] using hw'
    · subst hj; simpa [Item.word, WordNode.dualWord] using hw'
  have hc' : splitItems rf.1.program i (l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) =
      some (l₀, [it, Item.node p' false, Item.node p' true]) := by
    rw [splitItems_ones _ i _ hall (by simp; omega), hi]; simp
  have hd : splitItems rf.1.program (2 * (rf.1.program.word p).length) [it, Item.node p' false, Item.node p' true] =
      some ([it, Item.node p' false], [Item.node p' true]) := by
    rw [splitItems_ones _ _ _ (fun j hj => hall j (by simp at hj ⊢; tauto)) (by simp; omega), hwp]; rfl
  have hL : L rf.2.node = some ([], l₀ ++ [it] ++ [Item.node p' false, Item.node p' true]) := by
    rw [hA _ (by rw [e1]; simp [Record.pushExprs_length]; omega), e1, exprLegs_pushExprs_lt K _ _ hj, hl]
  rw [e1, e2, EL_push_mid, nodePlus_close K L _ _ rf.2.node i p (by rw [EL_push_lt _ _ hj]; exact hx) hL hc' hd] at hc
  simp only [Option.some.injEq] at hc
  subst hc
  have hx' := hm _ hx
  refine (hx'.mono ⟨_, e1⟩ le_rfl (by rw [e2]; omega)).same ?_
  simp [closeExpr, codesAt_comp, codesAt_tensor, codesAt_cup, codesAt_cap, codesAt_idPorts]

end Steps

end SymPlGH.Paper.Section14Record
