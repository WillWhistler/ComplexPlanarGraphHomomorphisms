module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMid
public import SymPlGH.Paper.Section14PlusDiscFamilyRotArmAt

/-!
# The left and right identity blocks at a chosen wrap of a rotation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (oR oL : Option (RotSide P))
  (ss : List (Option (RotSide P) × Option (RotSide P)))

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐈𝐝" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐒" => Option (RotSide P) × Option (RotSide P)

/-- Path from the rotation just before pairing to the wrap after pre. -/
def rotEdgePath (pre : List (ℕ × Bool)) : List Step :=
  inclPre oR ++ inclPre oL ++ seamWrapSteps ss pre.length

/-- Leaf of the chosen wrap. -/
abbrev rotEdgeBase (D : List (ℕ × Bool)) (dJ : 𝔻) (pre : List (ℕ × Bool)) (o : ℕ) : ℕ :=
  compressedBase (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (rotEdgePath oR oL ss pre) o

/-- Child inside a wrap, with the next seam if there are more ports. -/
def rotEdgeTail (suf : List (ℕ × Bool)) (Δ : 𝔻) : 𝔻 :=
  match suf with
  | [] => Δ
  | _ :: _ => seamDisc Cat oR oL (ss.headD (none,none)) (rotWraps' Cat ws oR oL ss.tail suf Δ)

/-- Actual child inside the wrap selected by the split pre ++ q :: suf. -/
abbrev rotEdgeInside (pre suf : List (ℕ × Bool)) (dJ : 𝔻) : 𝔻 :=
  rotEdgeTail Cat ws oR oL (ss.drop pre.length) suf (adjL Cat oR oL (adjR Cat oR oL dJ))


theorem rotEdge_wraps (hW : Cat.WordsListed ws)
    (pre : List (ℕ × Bool)) (q : ℕ × Bool) (suf : List (ℕ × Bool)) (Δ : 𝔻) :
    RotMidLayout (𝐖) (𝐅 (rotWraps' Cat ws oR oL ss (pre ++ q :: suf) Δ))
      (𝐅 (rotWrap Cat ws oR oL q (rotEdgeTail Cat ws oR oL (ss.drop pre.length) suf Δ)))
      (seamWrapSteps ss pre.length) (Cat.pws ws pre).length := by
  induction pre generalizing ss with
  | nil =>
    cases suf <;> exact .refl _ _
  | cons a pre ih =>
    have he : rotWraps' Cat ws oR oL ss (a :: pre ++ q :: suf) Δ =
        rotWrap Cat ws oR oL a (seamDisc Cat oR oL (ss.headD (none, none))
          (rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ)) := by
      cases pre <;> rfl
    let E := rotWraps' Cat ws oR oL ss.tail (pre ++ q :: suf) Δ
    have h := ((rotMid_wrap Cat ws oR oL hW a (seamDisc Cat oR oL (ss.headD (none, none)) E)).trans
      (rotMid_seam Cat ws oR oL (ss.headD (none, none)) E)).trans (ih ss.tail)
    have hw : Cat.pws ws (a :: pre) = Cat.pws ws [a] ++ Cat.pws ws pre := by
      simp [PlusCatalogue.pws]
    have hd : ss.drop (pre.length + 1) = ss.tail.drop pre.length := by cases ss <;> simp
    rw [he, hw, List.length_append, List.length_cons, hd, seamWrapSteps]
    simpa only [Nat.add_zero] using h

variable {D pre suf : List (ℕ × Bool)} {q : ℕ × Bool}

theorem rotEdge_layout (hW : Cat.WordsListed ws) (dJ : 𝔻) (hs : D = pre ++ q :: suf) :
    RotMidLayout (𝐖) (𝐅 (rotMidDisc Cat ws oR oL ss D dJ))
      (𝐅 (rotWrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ)))
      (rotEdgePath oR oL ss pre) (Cat.pws ws pre).length := by
  subst D
  have h := (rotMid_incl Cat ws oR oL _).trans
    (rotEdge_wraps Cat ws oR oL ss hW pre q suf (adjL Cat oR oL (adjR Cat oR oL dJ)))
  rw [Nat.zero_add] at h
  exact h

theorem rotEdge_sub (hW : Cat.WordsListed ws) (dJ : 𝔻) (hs : D = pre ++ q :: suf) :
    compressedSub (𝐅 (rotMidDisc Cat ws oR oL ss D dJ)) (rotEdgePath oR oL ss pre) =
      some (𝐅 (rotWrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ))) :=
  (rotEdge_layout Cat ws oR oL ss hW dJ hs).sub


theorem RotMidLayout.edges {W : WordProgram} {F J : CExpr P.R.signature} {p : List Step} {n : ℕ}
    (h : RotMidLayout W F J p n) (o j : ℕ) {a b : ℕ × ℕ}
    (ha : ((runTgt W J (compressedBase F p o)).map Prod.fst)[j]? = some a)
    (hb : ((runTgt W J (compressedBase F p o)).map Prod.fst)[(runTgt W J (compressedBase F p o)).length-1-j]? = some b) :
    ((runTgt W F o).map Prod.fst)[n+j]? = some a ∧
    ((runTgt W F o).map Prod.fst)[(runTgt W F o).length - 1 - (n+j)]? = some b := by
  have hj := (List.getElem?_eq_some_iff.mp ha).1
  rw [List.length_map] at hj
  refine ⟨(h.get_fst o j hj).trans ha, ?_⟩
  rw [h.length, show 2*n + (runTgt W J (compressedBase F p o)).length - 1 - (n+j) =
    n + ((runTgt W J (compressedBase F p o)).length-1-j) by omega, h.get_fst _ _ (by omega)]
  exact hb

private theorem rotEdge_id {w : Word} (h : Cat.Listed w) (o : ℕ) {j : ℕ} (hj : j < w.length) :
    ((runTgt (𝐖) (𝐈𝐝 w) o).map Prod.fst)[j]? = some (o + j,0) := by
  rw [← rotPos_ends, List.getElem?_map, wireIdent_src Cat ws _ (bandIds_single Cat ws w h) o j
    (by simpa [Section14Composite.leafPorts] using hj)]
  rfl

local notation "𝐘" => Cat.pws ws [q]
local notation "𝐧" => (portWordAt (𝐖) q).length
local notation "𝐩" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐢₀" => 𝐈𝐝 (𝐩)
local notation "𝐀" => 𝐈𝐝 (𝐘)
local notation "𝐃" => 𝐈𝐝 (dualStr (𝐊) (𝐘))
local notation "𝐂" => CExpr.tensor (𝐢₀) (Cat.cupPorts ws (Section14Composite.leafPorts Cat ws (𝐘)))
local notation "𝐈" => CExpr.tensor (flatten Cat ws (rotChi Cat ws oR oL q)) (𝐃)

section Wrap
variable (q : ℕ × Bool) (Δ : 𝔻) (o j : ℕ)
local notation "𝐁" => 𝐅 Δ
local notation "𝐄" => 𝐅 (rotWrap Cat ws oR oL q Δ)
local notation "𝐚" => o + leafCount (𝐂) + leafCount (𝐈)

/-- The two exterior identities of one wrap, at mirrored positions. -/
theorem rotEdge_wrap (hW : Cat.WordsListed ws) (hj : j < 𝐧) :
    ((runTgt (𝐖) (𝐄) o).map Prod.fst)[j]? = some ((𝐚) + j,0) ∧
    ((runTgt (𝐖) (𝐄) o).map Prod.fst)[(runTgt (𝐖) (𝐄) o).length - 1 - j]? =
      some ((𝐚) + leafCount (𝐀) + leafCount (𝐁) + (𝐧 - 1 - j),0) := by
  have hw : Cat.Listed (𝐘) := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  have hz : Cat.Listed (dualStr (𝐊) (𝐘)) := by rw [dualStr_eq, PlusCatalogue.listed_dual]; exact hw
  have hn : (𝐘).length = 𝐧 := by simp [PlusCatalogue.pws]
  have hn' : (dualStr (𝐊) (𝐘)).length = 𝐧 := by simp [dualStr, hn]
  have he : (𝐄) = CExpr.comp (𝐂) (.comp (𝐈) (.tensor (𝐀) (.tensor (𝐁) (𝐃)))) := rfl
  let f := runTgt (𝐖) (𝐀) (𝐚)
  let g := runTgt (𝐖) (𝐁) ((𝐚) + leafCount (𝐀))
  let r := runTgt (𝐖) (𝐃) ((𝐚) + leafCount (𝐀) + leafCount (𝐁))
  have hf : f.length = 𝐧 := (bandIds_tgt Cat ws _ hw _).trans hn
  have hr : r.length = 𝐧 := (bandIds_tgt Cat ws _ hz _).trans hn'
  rw [he]
  change ((f ++ (g ++ r)).map Prod.fst)[j]? = _ ∧
    ((f ++ (g ++ r)).map Prod.fst)[(f ++ (g ++ r)).length - 1 - j]? = _
  rw [List.map_append, List.map_append, List.length_append, List.length_append]
  constructor
  · rw [List.getElem?_append_left (by rw [List.length_map]; omega)]
    exact rotEdge_id Cat ws hw _ (by omega)
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      show f.length + (g.length + r.length) - 1 - j - f.length - g.length = 𝐧 - 1 - j by omega]
    exact rotEdge_id Cat ws hz _ (by omega)

end Wrap


variable (dJ : 𝔻) (o : ℕ)
local notation "𝐄" => 𝐅 (rotMidDisc Cat ws oR oL ss D dJ)
local notation "𝐁" => 𝐅 (rotEdgeInside Cat ws oR oL ss pre suf dJ)
local notation "𝐨" => rotEdgeBase Cat ws oR oL ss D dJ pre o
local notation "𝐚" => (𝐨) + leafCount (𝐂) + leafCount (𝐈)
local notation "𝐤" => (Cat.pws ws pre).length + j

/-- Both explicit lookups at the output before the final pairing. -/
theorem rotEdge_tgt (hW : Cat.WordsListed ws) (hs : D = pre ++ q :: suf) (j : ℕ) (hj : j < 𝐧) :
    ((runTgt (𝐖) (𝐄) o).map Prod.fst)[𝐤]? = some ((𝐚) + j,0) ∧
    ((runTgt (𝐖) (𝐄) o).map Prod.fst)[(runTgt (𝐖) (𝐄) o).length - 1 - (𝐤)]? =
      some ((𝐚) + leafCount (𝐀) + leafCount (𝐁) + (𝐧 - 1 - j),0) := by
  have h := rotEdge_wrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ) (𝐨) j hW hj
  exact (rotEdge_layout Cat ws oR oL ss hW dJ hs).edges o j h.1 h.2

variable (c₁ : List Item)
local notation "𝐐" => rotPorts Cat ws c₁
local notation "𝐍" => (portLens (𝐖) (Cat.ports ws c₁)).sum
local notation "𝐅₀" => 𝐅 (rotMidDisc Cat ws oR oL ss (𝐐) dJ)
local notation "𝐉" => 𝐅 dJ
local notation "𝐨𝐉" => rotMidChildBase Cat ws oR oL ss (𝐐) dJ o

/-- The wrap as a subexpression of the entire rotation, including its final pairing. -/
theorem rotEdge_full (hW : Cat.WordsListed ws) (c₂ : List Item) (hs : (𝐐) = pre ++ q :: suf) :
    let F := 𝐅 (rotDisc' Cat ws oR oL ss c₁ c₂ dJ)
    let p := [Step.compL] ++ inclPre oR ++ inclPre oL ++ seamWrapSteps ss pre.length
    compressedSub F p = some (𝐅 (rotWrap Cat ws oR oL q (rotEdgeInside Cat ws oR oL ss pre suf dJ))) ∧
    compressedBase F p o = rotEdgeBase Cat ws oR oL ss (𝐐) dJ pre o := by
  have h := rotEdge_sub Cat ws oR oL ss hW dJ hs
  simp only [rotEdgePath, List.append_assoc] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append, rotEdgeBase, rotEdgePath]
  exact ⟨h, rfl⟩

/-- All three lookup hypotheses of rotThird_input, from the endpoints at each wrap.
The relation is instantiated by the wire move with permutation one. -/
theorem rotEdge_inputs (hW : Cat.WordsListed ws) (key left : ℕ → ℕ × ℕ)
    (move : ℕ × ℕ → ℕ × ℕ → Prop)
    {m : ℕ} (hm : m = (runTgt (𝐖) (𝐉) (𝐨𝐉)).length)
    (himg : ∀ pre q suf, (𝐐) = pre ++ q :: suf → ∀ j < 𝐧,
      let a := rotEdgeBase Cat ws oR oL ss (𝐐) dJ pre o + leafCount (𝐂) + leafCount (𝐈)
      left (𝐤) = (a + j,0) ∧
      move (key (𝐤)) (a + leafCount (𝐀) + leafCount (𝐁) + (𝐧 - 1 - j),0)) :
    (∀ j < 𝐍, ((runTgt (𝐖) (𝐅₀) o).map Prod.fst)[j]? = some (left j)) ∧
    (∀ j z, ((runTgt (𝐖) (𝐉) (𝐨𝐉))[j]?).map Prod.fst = some z →
      ((runTgt (𝐖) (𝐅₀) o).map Prod.fst)[𝐍 + j]? = some z) ∧
    (∀ j < 𝐍, ∃ z, ((runTgt (𝐖) (𝐅₀) o).map Prod.fst)[𝐍 + m + j]? = some z ∧
      move (key (𝐍 - 1 - j)) z) := by
  have lay := rotMid_rotation Cat ws oR oL ss dJ hW c₁
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨pre,q,suf,j,hs,hj,rfl⟩ := rotArm_position Cat ws c₁ hk
    rw [(himg pre q suf hs j hj).1]
    exact (rotEdge_tgt Cat ws oR oL ss dJ o hW hs j hj).1
  · intro j z hz
    have hj := (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp hz).choose_spec.1).1
    rwa [List.getElem?_map, lay.get o j hj]
  · intro k hk
    obtain ⟨pre,q,suf,j,hs,hj,hk'⟩ := rotArm_position Cat ws c₁ (show 𝐍 - 1 - k < 𝐍 by omega)
    have hr := (rotEdge_tgt Cat ws oR oL ss dJ o hW hs j hj).2
    have hlen : (runTgt (𝐖) (𝐅₀) o).length = 2 * 𝐍 + m := by rw [hm]; exact lay.length o
    rw [show (runTgt (𝐖) (𝐅₀) o).length - 1 - (𝐤) = 𝐍 + m + k by omega] at hr
    rw [hk']
    exact ⟨_, hr, (himg pre q suf hs j hj).2⟩

end SymPlGH.Paper.Section14Record
