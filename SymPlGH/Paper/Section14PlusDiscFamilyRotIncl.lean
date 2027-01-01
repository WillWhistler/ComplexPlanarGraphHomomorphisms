module

public import SymPlGH.Paper.Section14PlusDiscRotHalves
public import SymPlGH.Paper.Section14PlusDiscFamilyGroupTree
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeBands
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam
public import SymPlGH.Paper.Section14DiscLinkedRot

/-! Source wires at the two initial inclusions of a rotated disc. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

section General

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (c : CExpr R₀.signature) (y : List (Fin d))

/-- The source at place j of a subexpression reaches the chosen letter without a move. -/
def RotInclSrc (l : H) (f : CExpr R₀.signature) (o vb j : ℕ) (a : ℕ × ℕ) : Prop :=
  ∃ z, ((runSrc ws f o)[j]?).map Prod.fst = some z ∧
    WireMove T code act inProgram outP X ws passes 1 c y z a 1 ∧
    movesPerm (srcMoves T code act inProgram outP X ws l f vb y j) = 1

variable {T code act inProgram outP X ws passes c y}
  {l : H} {f g : CExpr R₀.signature} {o vb j : ℕ} {a b : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐬" => srcMoves T code act inProgram outP X ws
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 c y
local notation "𝐛" => WireBands T code act inProgram outP X ws passes 1 c y
local notation "𝐈" => RotInclSrc T code act inProgram outP X ws passes c y

theorem RotInclSrc.of_labelsOne (hact : ∀ t, act t 1 = 1)
    (h : LabelsOne code f ((y.drop vb).take (nVars f)))
    (hx : ((runSrc ws f o)[j]?).map Prod.fst = some a) :
    𝐈 l f o vb j a :=
  ⟨a, hx, WireMove.refl _, movesPerm_srcMoves_of_labelsOne hact l f vb y j h⟩

theorem RotInclSrc.trans (h : 𝐈 l f o vb j a) (hb : 𝐰 a b 1) :
    𝐈 l f o vb j b := by
  obtain ⟨z, hz, hw, hm⟩ := h
  exact ⟨z, hz, hw.trans_one_left hb, hm⟩

/-- The reader's input letter and its variable represent the same source. -/
theorem RotInclSrc.reader {u : ℕ} {r : Fin R₀.letters}
    (h : 𝐈 l f o vb j (u,0)) (hr : (u,CExpr.read r) ∈ leavesFrom c 0 ∨
      (u,CExpr.select [r]) ∈ freeSelects c 0) : 𝐈 l f o vb j (u,1) := by
  have hw : 𝐰 (u,1) (u,0) 1 := by
    apply WireMove.step (st := .read u)
    exact ⟨⟨r,hr⟩,rfl,rfl⟩
  exact h.trans hw.symm_one

theorem RotInclSrc.comp (h : 𝐈 l f o vb j a) (g : CExpr R₀.signature) :
    𝐈 l (.comp f g) o vb j a := h

theorem RotInclSrc.tensor_left (h : 𝐈 (permLift (outP g) l) f o vb j a)
    (hact : ∀ t, act t 1 = 1) (hg : OccFree g = true) :
    𝐈 l (.tensor f g) o vb j a := by
  obtain ⟨z, hz, hw, hm⟩ := h
  obtain ⟨x,hx,-⟩ := Option.map_eq_some_iff.mp hz
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨z, ?_, hw, ?_⟩
  · rwa [runSrc, List.getElem?_append_left hj]
  · rw [length_runSrc] at hj
    rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws l f g vb y j hj, hm, one_mul]
    unfold armMove
    rw [topCL_occFree code act inProgram outP hact g hg, moveAtOpt_one]

theorem RotInclSrc.tensor_right (f : CExpr R₀.signature)
    (h : 𝐈 l g (o + leafCount f) (vb + nVars f) j a) :
    𝐈 l (.tensor f g) o vb (inLen ws f + j) a := by
  obtain ⟨z, hz, hw, hm⟩ := h
  refine ⟨z, ?_, hw, ?_⟩
  · rwa [runSrc, List.getElem?_append_right (by rw [length_runSrc]; omega), length_runSrc,
      Nat.add_sub_cancel_left]
  · rwa [srcMoves_tensor_right l f g vb y (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Pass from the inclusion behind an identity arm to the actual exposed source.
The connecting band is read at the output width of f. -/
theorem RotInclSrc.through_id {r : CExpr R₀.signature}
    (h : 𝐈 l g (o + leafCount (.tensor f r)) (vb + nVars (.tensor f r))
      ((runTgt ws f o).length + j) a)
    (hw : 𝐛 l (.comp (.tensor f r) g) o vb)
    (hact : ∀ t, act t 1 = 1) (hr : IsIdTree r) (hj : j < inLen ws r) :
    𝐈 l (.comp (.tensor f r) g) o vb (inLen ws f + j) a := by
  obtain ⟨z, hz, hz', hm⟩ := h
  have hj' : j < (runSrc ws r (o + leafCount f)).length := by rwa [length_runSrc]
  let x := (runSrc ws r (o + leafCount f))[j]
  have hx : (runSrc ws r (o + leafCount f))[j]? = some x := List.getElem?_eq_getElem hj'
  have ht : ((runTgt ws (.tensor f r) o).map Prod.fst)[(runTgt ws f o).length + j]? =
      some x.1 := by
    rw [List.getElem?_map, runTgt, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ← hr.ends, hx]
    rfl
  rw [← List.getElem?_map] at hz
  have hh := hw.here ht hz
  rw [hm] at hh
  have hsrc : 𝐈 l r (o + leafCount f) (vb + nVars f) j x.1 :=
    ⟨x.1, by rw [hx]; rfl, WireMove.refl _, movesPerm_srcMoves_occFree T code act inProgram outP X ws
      hact r hr.occFree l _ y _⟩
  exact ((RotInclSrc.tensor_right f hsrc).comp g).trans (hh.trans_one_left hz')

/-- Convert a disc source to the source clause of the two halves at its matched letter. -/
theorem RotInclSrc.matchT {S Cq rest : CExpr R₀.signature}
    {lT : H} {vbT : ℕ} {yT : List (Fin d)} {b : ℕ × ℕ}
    (h : 𝐈 l f o vb j a) (hact : ∀ t, act t 1 = 1) (hs : OccFree S = true)
    (hc : OccFree Cq = true) (he : a = b) :
    ∃ z, ((runSrc ws f o)[j]?).map Prod.fst = some z ∧ 𝐰 z b 1 ∧
      movesPerm (𝐬 lT (.comp (.tensor S Cq) rest) vbT yT j) = movesPerm (𝐬 l f vb y j) := by
  obtain ⟨z, hz, hw, hm⟩ := h
  refine ⟨z, hz, he ▸ hw, ?_⟩
  rw [hm, srcMoves]
  exact movesPerm_srcMoves_occFree T code act inProgram outP X ws hact _ (by simp [OccFree, hs, hc]) _ _ _ _

end General

section Prefix
variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr R₀.signature} {y : List (Fin d)}
  {l : H} {ir il colours srcL child nilE pair : CExpr R₀.signature} {o vb j : ℕ} {a : ℕ × ℕ}

local notation "𝐛" => WireBands T code act inProgram outP X ws passes 1 c y
local notation "𝐈" => RotInclSrc T code act inProgram outP X ws passes c y
local notation "𝐀" => CExpr.tensor ir srcL
local notation "𝐁" => CExpr.comp (CExpr.tensor colours il) child

/-- The right inclusion is the first exposed arm, with an identity on its right. -/
theorem rotInclR_src (hact : ∀ t, act t 1 = 1) (hfree : OccFree srcL = true)
    (h : LabelsOne code ir ((y.drop vb).take (nVars ir)))
    (hx : ((runSrc ws ir o)[j]?).map Prod.fst = some a) :
    𝐈 l (.comp (.comp 𝐀 child) pair) o vb j a :=
  (((RotInclSrc.of_labelsOne hact h hx).tensor_left hact hfree).comp child).comp pair

/-- With no right inclusion, the left inclusion is immediately exposed. -/
theorem rotInclL_src (hact : ∀ t, act t 1 = 1)
    (h : LabelsOne code il ((y.drop (vb + nVars colours)).take (nVars il)))
    (hx : ((runSrc ws il (o + leafCount colours))[j]?).map Prod.fst = some a) :
    𝐈 l (.comp 𝐁 pair) o vb (inLen ws colours + j) a :=
  (((RotInclSrc.of_labelsOne hact h hx).tensor_right colours).comp child).comp pair

/-- With both sides present the left source follows the identities of its port and then
the second arm of the left inclusion. The discarded empty body contributes no move. -/
theorem rotInclRL_src (hact : ∀ t, act t 1 = 1)
    (hw : 𝐛 l (.comp (.comp 𝐀 (.tensor 𝐁 nilE)) pair) o vb)
    (hs : IsIdTree srcL) (hn : OccFree nilE = true)
    (hlen : (runTgt ws ir o).length = inLen ws colours) (hj : j < inLen ws srcL)
    (h : LabelsOne code il ((y.drop (vb + nVars 𝐀 + nVars colours)).take (nVars il)))
    (hx : ((runSrc ws il (o + leafCount 𝐀 + leafCount colours))[j]?).map Prod.fst = some a) :
    𝐈 l (.comp (.comp 𝐀 (.tensor 𝐁 nilE)) pair) o vb (inLen ws ir + j) a := by
  have hi : 𝐈 (permLift (outP nilE) l) 𝐁 (o + leafCount 𝐀) (vb + nVars 𝐀)
      (inLen ws colours + j) a :=
    ((RotInclSrc.of_labelsOne hact h hx).tensor_right colours).comp child
  have h' := hi.tensor_left hact hn
  rw [← hlen] at h'
  exact (h'.through_id hw.comp_left hact hs hj).comp pair

end Prefix


section OnDisc
variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- Actual shape of a present inclusion. The output legs are identities, so its target
has the same width as the two colour identities beside the next inclusion. -/
def RotInclForm (r : RotSide P) : Prop :=
  ∃ (a : Letter) (k : Fin P.R.signature.coupons), r.incl.src = [a] ∧
    r.incl.expr = .comp (.tensor (.read (P.X.letterOf a)) (.identity (Cat.emptyAddr ws, false)))
      (.comp (.occ k) (.tensor (.identity (Cat.leafAddr ws (Cat.colourLetter r.side true),false))
        (.tensor (.identity (Cat.leafAddr ws (Cat.colourLetter r.side false),false))
          (.identity (Cat.emptyAddr ws, false)))))

theorem rotInclForm_of_sideSpec (K : RecordKit) {r : Record} {i tR tL j k : ℕ}
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) {ji ja : ℕ} (hj : ji < 2)
    {Yf uS uT : Word} {s : RotSide P}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT (some s)) :
    RotInclForm Cat r.program s := by
  obtain ⟨a,b,N,x,z,-,-,-,-,ha,-,-,-,hx,-,rfl⟩ := h
  rw [PlusCatalogue.occAt, Option.map_eq_some_iff] at hx
  obtain ⟨k',-,rfl⟩ := hx
  refine ⟨(N,true),k',ha,?_⟩
  simp only [ha, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, colourPair, List.length_singleton,
    discLeg_rotMap_incl Cat K he hj]
  rw [discLeg_rotMap_other Cat K he (jj := ji) (o := 1) (by omega),
      discLeg_rotMap_other Cat K he (jj := ji) (o := 1+1) (by omega)]

variable {Cat ws} {r s : RotSide P}
local notation "𝑊" => Cat.plusProgram ws
local notation "𝐂" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat (some r)))

theorem RotInclForm.in_len (h : RotInclForm Cat ws r) :
    inLen (𝑊) r.incl.expr = 1 := by
  obtain ⟨a, k, -, he⟩ := h
  simp [he, inLen, portWordAt, Cat.word_emptyAddr ws]

theorem RotInclForm.leaves (h : RotInclForm Cat ws r) :
    leafCount r.incl.expr = 6 := by
  obtain ⟨a, k, -, he⟩ := h
  rw [he]; rfl

theorem RotInclForm.out_len (h : RotInclForm Cat ws r) (o : ℕ) :
    (runTgt (𝑊) r.incl.expr o).length = inLen (𝑊) (𝐂) := by
  obtain ⟨a, k, -, he⟩ := h
  simp [he, runTgt, inLen, lettersAt, rotSideColours, colourPair, Section14Composite.leafPorts,
    PlusCatalogue.idPorts, portWordAt, Cat.word_emptyAddr ws]

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {c : CExpr P.R.signature} {y : List (Fin d)}
  {l : H} {o i vb : ℕ}
  {ss : List (Option (RotSide P) × Option (RotSide P))} {c₁ c₂ : List Item}
  {dJ : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐈" => RotInclSrc T code act inProgram outP X (𝑊) passes c y
local notation "𝐃" rt:arg lt:arg => flatten Cat ws (Disc.term (plusKinds Cat ws)
  (rotDisc' Cat ws rt lt ss c₁ c₂ dJ))

/-- The source of an inclusion is read at its first leaf. Its internal coupon label is
irrelevant because the source moves come from the first arm of the composite. -/
theorem RotInclForm.reader (h : RotInclForm Cat ws r) (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c r.incl.expr o i vb l) :
    𝐈 l r.incl.expr o vb 0 (o,1) := by
  obtain ⟨a, k, -, he⟩ := h
  rw [he] at hp ⊢
  apply RotInclSrc.reader (r := P.X.letterOf a)
  · apply RotInclSrc.comp
    exact RotInclSrc.of_labelsOne hact (by constructor <;> trivial) rfl
  · exact Or.inl (leavesFrom_posAt hp.compL.tens_l.posAt _ (List.mem_singleton_self _))

/-- The first input of the rotated disc reaches the right inclusion when present. -/
theorem rotInclR_on {left : Option (RotSide P)} (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 (some r) left) o i vb l) (hr : RotInclForm Cat ws r) :
    𝐈 l (𝐃 (some r) left) o vb 0 (o,1) := by
  simp only [rotDisc', inclR, Disc.term, Body.term, flatten] at hp ⊢
  apply RotInclSrc.comp
  apply RotInclSrc.comp
  apply RotInclSrc.tensor_left _ hact (occFree_idPorts Cat ws _)
  exact hr.reader hact hp.compL.compL.tens_l

/-- The lone left inclusion follows one empty identity leaf. -/
theorem rotInclL_on (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 none (some s)) o i vb l) (hs : RotInclForm Cat ws s) :
    𝐈 l (𝐃 none (some s)) o vb 0 (o+1,1) := by
  simp only [rotDisc', inclR, inclL, Disc.term, Body.term, flatten] at hp ⊢
  have hi : inLen (𝑊) (Cat.idPorts ws (Section14Composite.leafPorts Cat ws (rotSideColours Cat none))) = 0 := by
    simp [rotSideColours, Section14Composite.leafPorts, PlusCatalogue.idPorts, inLen, portWordAt,
      Cat.word_emptyAddr ws]
  apply RotInclSrc.comp
  apply RotInclSrc.comp
  have hh := (hs.reader (T := T) (code := code) (X := X) (inProgram := inProgram)
    (passes := passes) (y := y) hact hp.compL.compL.tens_r).tensor_right _
  rw [hi] at hh
  exact hh


/-- With both inclusions present the left input is relayed by the identity alongside
the right inclusion. It reaches the reader at leaf 6+1+2, counting from zero. -/
theorem rotInclRL_on (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 (some r) (some s)) o i vb l)
    (hr : RotInclForm Cat ws r) (hs : RotInclForm Cat ws s) (hlisted : Cat.Listed s.incl.src) :
    𝐈 l (𝐃 (some r) (some s)) o vb 1 (o+9,1) := by
  let ids := Cat.idPorts ws (Section14Composite.leafPorts Cat ws s.incl.src)
  have hs₁ : leafCount ids = 1 ∧ 0 < inLen (𝑊) ids := by
    obtain ⟨a,k,hes,-⟩ := hs
    have ha := hlisted a (by simp [hes])
    simp [ids, hes, Section14Composite.leafPorts, PlusCatalogue.idPorts, leafCount, inLen,
      portWordAt, Cat.word_leafAddr ws a ha]
  have hcol : leafCount (𝐂) = 2 := rfl
  have he : o + leafCount (.tensor r.incl.expr ids) + leafCount (𝐂) = o+9 := by
    rw [leafCount, hr.leaves, hs₁.1, hcol]
  simp only [rotDisc', inclR, inclL, sideSrc, Disc.term, Body.term, flatten] at hp ⊢
  apply RotInclSrc.comp
  have hw := PosAtL.wireBands (T := T) (code := code) (act := act) (inProgram := inProgram)
    (X := X) (ws := 𝑊) (passes := passes) (y := y) hp.compL
  have hi := hs.reader (T := T) (code := code) (X := X) (inProgram := inProgram)
    (passes := passes) (y := y) hact hp.compL.compR.tens_l.compL.tens_r
  have hi' := hi.tensor_right (𝐂)
  dsimp [ids] at he
  rw [← hr.out_len o, he] at hi'
  have h := RotInclSrc.through_id (j := 0) (a := (o+9,1)) (hw := hw)
    (hact := hact) (hr := IsIdTree.idPorts Cat ws _) (hj := hs₁.2)
  rw [hr.in_len] at h
  apply h
  apply RotInclSrc.tensor_left _ hact (occFree_idPorts Cat ws _)
  exact hi'.comp _

/-- The inclusion reader named at an initial side, counting the right side first. -/
def rotInclLetter (o : ℕ) (right : Option (RotSide P)) (j : ℕ) : ℕ × ℕ :=
  match right with
  | none => (o + 1, 1)
  | some _ => if j = 0 then (o, 1) else (o + 9, 1)

variable {right left : Option (RotSide P)}

/-- Each actual initial place is wired to the variable of the corresponding inclusion reader. -/
theorem rotIncl_on (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 right left) o i vb l)
    (hr : ∀ r ∈ right, RotInclForm Cat ws r) (hs : ∀ s ∈ left, RotInclForm Cat ws s)
    (hlisted : Cat.Listed (sideSrc left)) {j : ℕ}
    (hj : j < (sideSrc right ++ sideSrc left).length) :
    𝐈 l (𝐃 right left) o vb j (rotInclLetter o right j) := by
  have hlen {u : Option (RotSide P)} (hu : ∀ r ∈ u, RotInclForm Cat ws r) :
      (sideSrc u).length = u.toList.length := by
    cases u with
    | none => rfl
    | some r =>
      obtain ⟨a, -, he, -⟩ := hu r rfl
      rw [sideSrc, he]; rfl
  rw [List.length_append, hlen hr, hlen hs] at hj
  cases right with
  | none =>
    cases left with
    | none => exact False.elim (Nat.not_lt_zero _ hj)
    | some s =>
      have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst j
      exact rotInclL_on hact hp (hs s rfl)
  | some r =>
    cases j with
    | zero => exact rotInclR_on hact hp (hr r rfl)
    | succ j =>
      cases left with
      | none => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hj))
      | some s =>
        have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hj))
        subst j
        exact rotInclRL_on hact hp (hr r rfl) (hs s rfl) hlisted

variable {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {rest : CExpr P.R.signature}
  {lT : H} {oT vbT : ℕ} {yT : List (Fin d)} {ps qs : List (ℕ × Bool)}

local notation "𝐄" => CExpr.comp (.tensor (Cat.idPorts ws ps) (Cat.cupPorts ws qs)) rest
local notation "𝐬" => srcMoves T code act inProgram outP X (𝑊)
local notation "𝐰" => WireMove T code act inProgram outP X (𝑊) passes 1 c y

/-- The source clause of RotSidesHalf for the actual pair of identities and cups in
the expansion. Only the images of the initial identity letters are used. -/
theorem rotIncl_src (hact : ∀ t, act t 1 = 1)
    (hp : PosAtL outP 1 c (𝐃 right left) o i vb l)
    (hr : ∀ r ∈ right, RotInclForm Cat ws r) (hs : ∀ s ∈ left, RotInclForm Cat ws s)
    (hlisted : Cat.Listed (sideSrc left))
    (hlen : inLen (𝑊) (Cat.idPorts ws ps) = (sideSrc right ++ sideSrc left).length)
    (hlm : ∀ j x, (runSrc (𝑊) (Cat.idPorts ws ps) oT)[j]? = some x → U x.1 →
      lm x.1 = rotInclLetter o right j) :
    ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc (𝑊) 𝐄 oT)[j]? = some x → U x.1 →
    ∃ z, ((runSrc (𝑊) (𝐃 right left) o)[j]?).map Prod.fst = some z ∧ 𝐰 z (lm x.1) 1 ∧
      movesPerm (𝐬 lT 𝐄 vbT yT j) = movesPerm (𝐬 l (𝐃 right left) vb y j) := by
  intro j x hx hu
  simp only [runSrc, runSrc_cupPorts, List.append_nil] at hx
  have hj := (List.getElem?_eq_some_iff.mp hx).1
  rw [length_runSrc, hlen] at hj
  obtain ⟨z, hz, hw, hm⟩ := rotIncl_on (T := T) (code := code) (inProgram := inProgram)
    (X := X) (passes := passes) (y := y) hact hp hr hs hlisted hj
  rw [hlm j x hx hu]
  refine ⟨z, hz, hw, ?_⟩
  rw [hm, srcMoves]
  exact movesPerm_srcMoves_of_labelsOne hact _ _ _ _ _ (labelsOne_of_occless code _ _
    ⟨occless_idPorts Cat ws ps, occless_cupPorts Cat ws qs⟩)

end OnDisc




end SymPlGH.Paper.Section14Record
