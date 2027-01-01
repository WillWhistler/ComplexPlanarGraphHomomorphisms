module

public import SymPlGH.Paper.Section14PlusC1CupDataProg
public import SymPlGH.Paper.Section14PlusDiscTextGeometryKeyRotMap

/-!
# The path to the disc of the map of the form, from the symbolic data with the seams (Lemma 14.36)

At a map of a rotated form of a well-typed linear record of the target shape, the path `Record.rotPathData'` to the
disc of the map of the form inside the disc with the seams is read off the symbolic data of the disc with the seams
(`rotMapDataS2`): the two sides and the seams say only which inclusions are present (`rotPathOfS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData}

/-- The steps of one wrap of a chain of wraps. -/
def wrapStepsR : List Step := [Step.compR, Step.compR, Step.tens_r, Step.tens_l]

/-- **The path to the disc of the map of the form from the symbolic data of the disc with the seams.** -/
def rotPathOfS (d : Option (SRotSide P) × Option (SRotSide P) × List (SSeam P) × List Item × List Item) : List Step :=
  [Step.compL] ++ inclPre d.1 ++ inclPre d.2.1 ++ (d.2.2.1.flatMap fun s => wrapStepsR ++ seamPre s) ++ wrapStepsR ++
    inclPre d.2.1 ++ inclPre d.1

theorem inclPre_map {α β : Type} (f : α → β) (o : Option α) : inclPre (o.map f) = inclPre o := by
  cases o <;> rfl

theorem seamInnerSteps_flat : ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (n : ℕ), ss.length = n →
    seamInnerSteps ss (n + 1) = (ss.flatMap fun s => wrapStepsR ++ seamPre s) ++ wrapStepsR
  | [], 0, _ => rfl
  | s :: ss, m + 1, h => by
      rw [seamInnerSteps, List.tail_cons, seamInnerSteps_flat ss m (by simpa using h)]
      simp [wrapStepsR]

theorem length_of_seamsOf {Cat : PlusCatalogue P} {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    {cands : Bool → List Letter} {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat ws leg cands i oR oL D m k = some ss → ss.length = k
  | _, 0, ss, h => by simp [seamsOf] at h; subst h; rfl
  | m, k + 1, ss, h => by
      simp only [seamsOf] at h
      rcases h1 : seamSide Cat ws leg cands i 0 3 m D oR with _ | sR <;> rw [h1] at h
      · cases h
      rcases h2 : seamSide Cat ws leg cands i 1 2 m D oL with _ | sL <;> simp only [h2, Option.bind_some,
        Option.bind_none, reduceCtorEq] at h
      rcases h3 : seamsOf Cat ws leg cands i oR oL D (m + 1) k with _ | ss' <;> rw [h3] at h
      · cases h
      · simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp [length_of_seamsOf (m + 1) k h3]

theorem rotPorts_ne_nil' (Cat : PlusCatalogue P) (ws : WordProgram) (c : List Item) : rotPorts Cat ws c ≠ [] := by
  unfold rotPorts; split <;> simp_all

/-- **The path of the seams from the symbolic data.** -/
theorem rotInnerPath_eq_rotPathOfS (Cat : PlusCatalogue P) (ws : WordProgram) (oR oL : Option (RotSide P))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    (hl : ss.length = (rotPorts Cat ws c₁).length - 1) :
    rotInnerPath oR oL ss (rotPorts Cat ws c₁).length =
      rotPathOfS ((oR.map (sRotSideOf Cat ws)), (oL.map (sRotSideOf Cat ws)), ss.map (symSeam Cat ws), c₁, c₂) := by
  have hn : (rotPorts Cat ws c₁).length = ss.length + 1 := by
    have := List.length_pos_of_ne_nil (rotPorts_ne_nil' Cat ws c₁); omega
  rw [hn, rotInnerPath, seamInnerSteps_flat ss _ rfl, rotPathOfS]
  simp only [inclPre_map, List.flatMap_map]
  have : ∀ s : Option (RotSide P) × Option (RotSide P), seamPre (symSeam Cat ws s) = seamPre s := by
    intro s; simp [seamPre, symSeam, inclPre_map]
  simp only [this, List.append_assoc]

variable (Cat : PlusCatalogue P) (K : RecordKit) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (cands : Bool → List Letter)

/-- **The path to the disc of the map of the form in the disc with the seams is read off the symbolic data with the
seams**, at a map of a rotated form of a well-typed linear record of the target shape. -/
theorem rotPathData'_eq (r : Record) {i tR tL j k : ℕ} (hE : r.exprs[i]? = some (.rotMap tR tL j k))
    (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs) :
    Record.rotPathData' Cat K r leg cands i tR tL j k =
      (rotMapDataS2 Cat r.program leg cands K (r.exprLegs K) i tR tL j k).map rotPathOfS := by
  unfold Record.rotPathData' rotMapDataS2 rotMapData
  rcases hR : r.exprLegs K tR with _ | lR
  · rfl
  rcases hL : r.exprLegs K tL with _ | lL
  · rfl
  rcases hJ : r.exprLegs K j with _ | lJ
  · rfl
  simp only []
  rcases h1 : splitItems r.program k lJ.2 with _ | cJ <;>
    rcases h2 : splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 with _ | cR <;>
    rcases h3 : splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 with _ | cL <;>
    rcases h4 : splitItems r.program k lL.2 with _ | cLt <;> rcases h5 : splitItems r.program k lR.2 with _ | cRt <;>
    try rfl
  simp only []
  rcases hoR : rotSidePieces Cat r.program leg K i 0 3 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cR.1) (itemsWord r.program cRt.2) with _ | oR <;>
    rcases hoL : rotSidePieces Cat r.program leg K i 1 2 (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
      (itemsWord r.program cL.1) (itemsWord r.program cLt.2) with _ | oL
  · simp
  · simp
  · simp
  have hkey : Record.rotMapData Cat K r leg i tR tL j k =
      some (cJ.1, oR.isSome, oL.isSome, max 1 (Cat.ports r.program (cR.1 ++ cL.1)).length) := by
    simp [Record.rotMapData, hR, hL, hJ, h1, h2, h3, h4, h5, hoR, hoL]
  have hall : cJ.1.all (itemIsNode r.program) = true := KeyRot.all_items r leg hE hwt hlin hs hkey
  simp only [hall, ite_true, Option.bind_some]
  rw [← seamsOf_sym i oR oL cJ.1 hall (sideCur_of_rotSidePieces hoR) (sideCur_of_rotSidePieces hoL)]
  rcases hss : seamsOf Cat r.program leg cands i oR oL (rotPorts Cat r.program cJ.1) 1
      ((rotPorts Cat r.program cJ.1).length - 1) with _ | ss
  · rfl
  · simp only [Option.map_some, Option.some.injEq]
    exact rotInnerPath_eq_rotPathOfS Cat r.program oR oL ss cJ.1 cJ.2 (length_of_seamsOf _ _ hss)

end SymPlGH.Paper.Section14Composite
