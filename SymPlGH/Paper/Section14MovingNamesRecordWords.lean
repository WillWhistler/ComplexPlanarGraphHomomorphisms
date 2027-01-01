module

public import SymPlGH.Paper.Section14MovingNamesWords
public import SymPlGH.Paper.Section14DecorationsRecordNames
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansPasses

/-!
# The values of Lemma 14.47 at `D⁺` are words in the leaves of its root (Section 14.10, Lemma 14.54 (ML3))

At a record whose expansion `D⁺` closes, the lists of the leaves of Lemma 14.47 (`Record.leafVals`: the values of the
joints of the ribbons and of the chains from the starts) are, as functions of the text tuple `y`, the values at the
leaves of the root of fixed words (`PairWord`): every band is a product of top labels of arms
(`bandPair_word`), and every crossing is trivial, the tables of `D⁺` being `Y a → a' Y` with `σ a = σ a' = 1`
(`TablesPass`). Hence so are the bijections `aOcc`, `bSlot` and `wLeaf` of Lemma 14.47 (`recordWords_aOcc`,
`recordWords_bSlot`, `recordWords_wLeaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Decorations SymPlGH.Paper.Decorations.RibbonDiagram
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## Crossings of a word with a letter of permutation one -/

section Shape

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H)

theorem wordPerm_take_append_one (Y : List (Fin n)) {a : Fin n} (ha : σ a = 1) (i : ℕ) :
    wordPerm σ ((Y ++ [a]).take i) = wordPerm σ (Y.take i) := by
  rw [List.take_append, wordPerm_append]
  cases h : i - Y.length with
  | zero => simp
  | succ m => simp [wordPerm, ha]

/-- **The change of lift across `Y a → a' Y`, `σ a = σ a' = 1`, of the letter `j - 1` of the source continued by the
letter `j` of the target is trivial.** -/
theorem lift_cross_eq (Y : List (Fin n)) {a a' : Fin n} (ha : σ a = 1) (ha' : σ a' = 1) (j : ℕ) (ρ : H) :
    wordPerm σ ((Y ++ [a]).take (j - 1)) * permLift (wordPerm σ (Y ++ [a])) ρ =
      wordPerm σ ((a' :: Y).take j) * permLift (wordPerm σ (a' :: Y)) ρ := by
  have h1 : wordPerm σ (Y ++ [a]) = wordPerm σ Y := by
    have := wordPerm_take_append_one σ Y ha (Y.length + 1)
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at this
  rw [wordPerm_take_append_one σ Y ha, h1]
  cases j with
  | zero => simp [wordPerm, ha']
  | succ j => simp [wordPerm, ha']

end Shape

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {RT : RecordDatum P.L} {G : Type}
  [Group G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d)

/-- **The tables of `D⁺` are crossings `Y a → a' Y` of a word with letters of permutation one.** -/
def TablesPass : Prop :=
  ∀ o l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 →
    ∃ (Y : Word) (a a' : Letter), portWordAt (Record.tws Cat K r) s = Y ++ [a] ∧
      portWordAt (Record.tws Cat K r) t = a' :: Y ∧ TL.σ (P.X.letterOf a) = 1 ∧ TL.σ (P.X.letterOf a') = 1

/-- **A value of the text tuple that is the value at the leaves of the root of `D⁺` of a fixed word**, on the global
slots: `y ↦ listHom (F y)` is `y ↦ W(leaves of the root at y)` for one free word `W` (Lemma 14.54 (ML3)). -/
def PairWord (F : List (Fin d) → RT.Perms ⋊[actHom hτ.act hτ.mul] G) : Prop :=
  ∃ V : FreeGroup ℕ, ∀ y, listHom hτ.act hτ.mul (F y) =
    FreeGroup.lift (leafSlot TL code P.X (Record.tws Cat K r) (Record.plusD Cat K r) τ y) V

/-- **The values that are words in the leaves of the root form a group.** -/
def pairWords : Subgroup (List (Fin d) → RT.Perms ⋊[actHom hτ.act hτ.mul] G) where
  carrier := {F | PairWord Cat K r TL hτ code F}
  one_mem' := ⟨1, fun y => by simp⟩
  mul_mem' := by
    rintro F F' ⟨V, hV⟩ ⟨V', hV'⟩
    exact ⟨V * V', fun y => by simp only [Pi.mul_apply, map_mul, hV y, hV' y]⟩
  inv_mem' := by
    rintro F ⟨V, hV⟩
    exact ⟨V⁻¹, fun y => by simp only [Pi.inv_apply, map_inv, hV y]⟩

theorem mem_pairWords {F : List (Fin d) → RT.Perms ⋊[actHom hτ.act hτ.mul] G} :
    F ∈ pairWords Cat K r TL hτ code ↔ PairWord Cat K r TL hτ code F := Iff.rfl

variable {Cat K r TL hτ code}

theorem liftPair_self (l : G) : liftPair hτ l l = 1 := by
  unfold liftPair
  rw [inv_mul_cancel]
  rfl

variable (htr : Cat.TransColour) (hcov : r.Covered Cat K) (hpassT : TablesPass Cat K r TL)
include htr hcov hpassT

/-- **The change of lift of a crossing between two occurrences of a flattened node of positive length is trivial.** -/
theorem crossVal_eq_one {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) {B₁ B₂ : OccBlock}
    (hB₁ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₁)
    (hB₂ : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B₂) {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B₁ B₂) :
    crossVal Cat K TL hτ r X o B₁ B₂ = 1 := by
  obtain ⟨l, s, t, hl, hall⟩ := crossStep_passes Cat K htr r hcov hX hB₁ hB₂ h
  obtain ⟨j, -, ⟨-, hcont⟩, h1, h2⟩ := hall 0 hL
  obtain ⟨-, -, -, -, hb1, -⟩ := h
  have hlD : (o, CExpr.table l s t) ∈ leavesFrom (Record.plusD Cat K r) 0 := by
    have := table_plusD Cat K r htr hcov hX hB₁ (l := l) (s := s) (t := t) (by rw [hb1]; exact hl)
    rwa [hb1] at this
  obtain ⟨Y, a, a', hs, ht, ha, ha'⟩ := hpassT o l s t hlD
  have hlD' := hlD
  rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0] at hlD'
  obtain ⟨e, he, he'⟩ := List.mem_map.mp hlD'
  obtain ⟨o', ℓ', ρo⟩ := e
  simp only [Prod.mk.injEq] at he'
  obtain ⟨ho, hℓ⟩ := he'
  rw [ho, hℓ] at he
  have hla := leafAt_of_mem TL he
  unfold crossVal
  rw [hla]
  rw [h1, h2, hcont]
  dsimp only
  have hlen : (inLettersC P.X (Record.tws Cat K r) (.table l s t)).length = (portWordAt (Record.tws Cat K r) s).length :=
    List.length_map _
  rw [hlen, Nat.add_sub_cancel_left]
  have e := lift_cross_eq TL.σ (Y.map P.X.letterOf) ha ha' j ρo
  change liftPair hτ (wordPerm TL.σ (((portWordAt (Record.tws Cat K r) s).map P.X.letterOf).take (j - 1)) *
      permLift (wordPerm TL.σ ((portWordAt (Record.tws Cat K r) s).map P.X.letterOf)) ρo)
    (wordPerm TL.σ (((portWordAt (Record.tws Cat K r) t).map P.X.letterOf).take j) *
      permLift (wordPerm TL.σ ((portWordAt (Record.tws Cat K r) t).map P.X.letterOf)) ρo) = 1
  rw [hs, ht]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [e]
  exact liftPair_self _

/-- **A crossing step of one letter is trivial.** -/
theorem stepPairOne_cross_eq_one {o j : ℕ} {x z : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) (.cross o j) x z)
    (y : List (Fin d)) (dir : Bool) :
    Record.stepPairOne Cat K TL hτ code r y (.cross o j, dir) = 1 := by
  obtain ⟨l, s, t, hl, -, -, -, -⟩ := hs
  obtain ⟨Y, a, a', hsY, htY, ha, ha'⟩ := hpassT o l s t hl
  have hl' := hl
  rw [leavesFrom_eq_leafInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0] at hl'
  obtain ⟨e, he, he'⟩ := List.mem_map.mp hl'
  obtain ⟨o', ℓ', ρo⟩ := e
  simp only [Prod.mk.injEq] at he'
  obtain ⟨ho, hℓ⟩ := he'
  rw [ho, hℓ] at he
  have hla := leafAt_of_mem TL he
  have e := lift_cross_eq TL.σ (Y.map P.X.letterOf) ha ha' j ρo
  have hv : liftPair hτ (wordPerm TL.σ ((inLettersC P.X (Record.tws Cat K r) (.table l s t)).take (j - 1)) *
        permLift (inPC TL P.X (Record.tws Cat K r) (.table l s t)) ρo)
      (wordPerm TL.σ ((outLettersC P.X (Record.tws Cat K r) (.table l s t)).take j) *
        permLift (outPC TL P.X (Record.tws Cat K r) (.table l s t)) ρo) = 1 := by
    change liftPair hτ (wordPerm TL.σ (((portWordAt (Record.tws Cat K r) s).map P.X.letterOf).take (j - 1)) *
        permLift (wordPerm TL.σ ((portWordAt (Record.tws Cat K r) s).map P.X.letterOf)) ρo)
      (wordPerm TL.σ (((portWordAt (Record.tws Cat K r) t).map P.X.letterOf).take j) *
        permLift (wordPerm TL.σ ((portWordAt (Record.tws Cat K r) t).map P.X.letterOf)) ρo) = 1
    rw [hsY, htY]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [e]
    exact liftPair_self _
  simp only [Record.stepPairOne, hla, hv]
  cases dir <;> simp

/-! ## The steps, joints, ribbons and starts of `D⁺` -/

variable (hleafU : ∀ c : CExpr P.R.signature, IsLeafC c → (∀ k, c ≠ .occ k) →
    ∀ {E : Σ u v, OExpr P.R.signature u v} {ps : List ℕ}, CExpr.expandVars P.X (Record.tws Cat K r) c = some (E, ps) →
      wordPerm TL.σ E.1 = wordPerm TL.σ E.2.1)
  (hE : ∃ (E : Σ u v, OExpr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars P.X (Record.tws Cat K r) (Record.plusD Cat K r) = some (E, ps))
include hleafU hE

omit htr hcov hpassT in
/-- **The pair of a band of `D⁺`, in either direction, is a word in the leaves of the root.** -/
theorem bandPair_rec_word {i : ℕ} (hi : i < (compPairs (Record.tws Cat K r) (Record.plusD Cat K r) 0).length)
    (k : ℕ) (dir : Bool) :
    PairWord Cat K r TL hτ code (fun y => if dir then bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r))
        (outP := outPC TL P.X (Record.tws Cat K r)) (X := P.X) (ws := Record.tws Cat K r) 1 (Record.plusD Cat K r) y i k
      else (bandPair hτ code (inProgram := inPC TL P.X (Record.tws Cat K r))
        (outP := outPC TL P.X (Record.tws Cat K r)) (X := P.X) (ws := Record.tws Cat K r) 1
          (Record.plusD Cat K r) y i k)⁻¹) := by
  have hi' : i < (compInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 0).length := by
    rwa [compPairs_eq_compInfo (outP := outPC TL P.X (Record.tws Cat K r)) 1 (Record.plusD Cat K r) 0 0,
      List.length_map] at hi
  obtain ⟨V, hV⟩ := bandPair_word hτ code hleafU hE hi' k
  cases dir
  · exact ⟨V⁻¹, fun y => by simp only [Bool.false_eq_true, ite_false, map_inv, hV y]⟩
  · exact ⟨V, fun y => by simp only [ite_true, hV y]⟩

/-- **The value of a step between two occurrences of a flattened node of positive length is a word in the leaves of
the root**: a band is a product of top labels of arms, a crossing is trivial. -/
theorem stepVal_word {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {sd : StepData}
    (hsd : Record.occStepData Cat K r X B B' = some sd) :
    PairWord Cat K r TL hτ code (fun y => Record.stepVal Cat K TL hτ code r y X B B') := by
  have hsound := stepData_sound (Record.tws Cat K r) hB hB' hsd
  rcases sd with ⟨i, k, fwd⟩ | ⟨o, fwd⟩
  · cases fwd
    · obtain ⟨Tl, Sr, hi, -⟩ := bandStep_plusD Cat K r htr hcov hX hB' hB hsound
      obtain ⟨V, hV⟩ := bandPair_rec_word hleafU hE (List.getElem?_eq_some_iff.mp hi).1 k false
      exact ⟨V, fun y => by dsimp only; rw [stepVal_band Cat K TL hτ code r y hsd]; exact hV y⟩
    · obtain ⟨Tl, Sr, hi, -⟩ := bandStep_plusD Cat K r htr hcov hX hB hB' hsound
      obtain ⟨V, hV⟩ := bandPair_rec_word hleafU hE (List.getElem?_eq_some_iff.mp hi).1 k true
      exact ⟨V, fun y => by dsimp only; rw [stepVal_band Cat K TL hτ code r y hsd]; exact hV y⟩
  · cases fwd
    · exact ⟨1, fun y => by
        dsimp only
        rw [stepVal_cross Cat K TL hτ code r y hsd, crossVal_eq_one htr hcov hpassT hX hL hB' hB hsound]
        simp⟩
    · exact ⟨1, fun y => by
        dsimp only
        rw [stepVal_cross Cat K TL hτ code r y hsd, crossVal_eq_one htr hcov hpassT hX hL hB hB' hsound]
        simp⟩

variable (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
  Record.ChainSpec Cat K r X C)
include hspec

/-- **The value of a joint of a ribbon of `D⁺` is a word in the leaves of the root.** -/
theorem jointVal_word {X k : ℕ} (hX : X < Cat.n0 r.program) (hk : k < (Record.descR Cat K r X).length) :
    PairWord Cat K r TL hτ code (fun y => Record.jointVal Cat K r TL hτ code y X k) := by
  unfold Record.descR at hk
  split_ifs at hk with hL
  · cases hC : Record.chainOfF Cat K r X with
    | none => rw [hC] at hk; simp at hk
    | some C =>
        rw [hC] at hk
        simp only [Option.map_some, Option.getD_some, List.length_map] at hk
        by_cases hk1 : k + 1 < C.1.length
        · obtain ⟨e, e', he, he', hoe, hoe', hsd⟩ := (hspec X C hX hL hC).joints k hk1
          obtain ⟨sd, hsd'⟩ := Option.isSome_iff_exists.mp hsd
          obtain ⟨V, hV⟩ := stepVal_word htr hcov hpassT hleafU hE hX hL hoe hoe' hsd'
          refine ⟨V, fun y => ?_⟩
          have hjv : Record.jointVal Cat K r TL hτ code y X k = Record.stepVal Cat K TL hτ code r y X e.2 e'.1 := by
            unfold Record.jointVal
            rw [hC]
            simp only [List.getElem?_eq_getElem (by omega : k < C.1.length), List.getElem?_eq_getElem hk1,
              Option.bind_some, he, he']
          dsimp only
          rw [hjv]
          exact hV y
        · refine ⟨1, fun y => ?_⟩
          have hjv : Record.jointVal Cat K r TL hτ code y X k = 1 := by
            unfold Record.jointVal
            rw [hC]
            simp only [List.getElem?_eq_none (by omega : C.1.length ≤ k + 1), Option.bind_none]
            split <;> simp_all
          dsimp only
          rw [hjv]
          simp
  · simp at hk

/-- **The value of the ribbon of a flattened node of positive length is a word in the leaves of the root.** -/
theorem ribbonValD_word {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) :
    PairWord Cat K r TL hτ code (fun y => Record.ribbonValD Cat K TL hτ code r y X) := by
  let stepF : ℕ → OccBlock → OccBlock → (List (Fin d) → RT.Perms ⋊[actHom hτ.act hτ.mul] G) :=
    fun X B B' y => Record.stepVal Cat K TL hτ code r y X B B'
  have hmem := ribbonValF_mem Cat K r (pairWords Cat K r TL hτ code) stepF (fun X' C hX' hL' hC k hk => by
    obtain ⟨e, e', he, he', hoe, hoe', hsd⟩ := (hspec X' C hX' hL' hC).joints k hk
    obtain ⟨sd, hsd'⟩ := Option.isSome_iff_exists.mp hsd
    have h1 : Record.pieceEndsD Cat K r X' C.1[k] = e := by unfold Record.pieceEndsD; rw [he]; rfl
    have h2 : Record.pieceEndsD Cat K r X' C.1[k + 1] = e' := by unfold Record.pieceEndsD; rw [he']; rfl
    rw [h1, h2]
    exact stepVal_word htr hcov hpassT hleafU hE hX' hL' hoe hoe' hsd') (Cat.n0 r.program + 1) X hX hL
  have e : (fun y => Record.ribbonValD Cat K TL hτ code r y X) = Record.ribbonValF Cat K stepF r (Cat.n0 r.program + 1) X := by
    funext y
    exact ribbonValF_map (Pi.evalMonoidHom (fun _ : List (Fin d) => RT.Perms ⋊[actHom hτ.act hτ.mul] G) y) stepF
      Cat K r _ X
  rw [e]
  exact hmem

omit hspec in
/-- **A step of the chain of one letter is a word in the leaves of the root.** -/
theorem stepPairOne_word {st : FlowStep} {x z : ℕ × ℕ}
    (hs : StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) (Record.plusD Cat K r) st x z) (dir : Bool) :
    PairWord Cat K r TL hτ code (fun y => Record.stepPairOne Cat K TL hτ code r y (st, dir)) := by
  cases st with
  | band i k =>
      obtain ⟨Tl, Sr, hi, -⟩ := hs
      obtain ⟨V, hV⟩ := bandPair_rec_word hleafU hE (List.getElem?_eq_some_iff.mp hi).1 k dir
      exact ⟨V, fun y => hV y⟩
  | cross o j =>
      exact ⟨1, fun y => by dsimp only; rw [stepPairOne_cross_eq_one htr hcov hpassT hs]; simp⟩
  | read o => exact ⟨1, fun y => by simp [Record.stepPairOne]⟩

/-- **The value of a chain from the start of a run is a word in the leaves of the root.** -/
theorem startVal_word : ∀ (steps : List StartStep) (x x' : ℕ × ℕ),
    Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x steps x' →
    PairWord Cat K r TL hτ code (fun y => Record.startVal Cat K TL hτ code r y steps)
  | [], _, _, _ => ⟨1, fun y => by simp [Record.startVal]⟩
  | .step st true :: rest, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      exact (pairWords Cat K r TL hτ code).mul_mem (startVal_word rest z x' hr)
        (stepPairOne_word htr hcov hpassT hleafU hE hz true)
  | .step st false :: rest, x, x', h => by
      obtain ⟨z, hz, hr⟩ := h
      exact (pairWords Cat K r TL hτ code).mul_mem (startVal_word rest z x' hr)
        (stepPairOne_word htr hcov hpassT hleafU hE hz false)
  | .ribbon X p true :: rest, x, x', h => by
      obtain ⟨C, hX, hp, hC, -, hr⟩ := h
      exact (pairWords Cat K r TL hτ code).mul_mem (startVal_word rest _ x' hr)
        (ribbonValD_word htr hcov hpassT hleafU hE hspec hX (by omega))
  | .ribbon X p false :: rest, x, x', h => by
      obtain ⟨C, hX, hp, hC, -, hr⟩ := h
      exact (pairWords Cat K r TL hτ code).mul_mem (startVal_word rest _ x' hr)
        ((pairWords Cat K r TL hτ code).inv_mem (ribbonValD_word htr hcov hpassT hleafU hE hspec hX (by omega)))
  | .read o :: rest, x, x', h => by
      obtain ⟨-, -, hr⟩ := h
      exact startVal_word rest _ x' hr

/-! ## The bijections of Lemma 14.47 at `D⁺` -/

omit htr hcov hpassT hleafU hE hspec in
variable (Cat K r TL hτ code) in
/-- The lists of the leaves of Lemma 14.47 as functions of the text tuple. -/
def leafValsF (ℓ : ℕ) : List (Fin d) → RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  fun y => Record.leafVals Cat K r TL hτ code y ℓ

omit htr hcov hpassT hleafU hE hspec in
theorem trV_rd_of_not {M : Type*} [Group M] (lv : ℕ → M) {X k : ℕ}
    (h : ¬ (X < Cat.n0 r.program ∧ k < (Record.descR Cat K r X).length)) :
    (Record.ribbonDiagram Cat K r).trV lv X k = 1 := by
  have ht : (Record.ribbonDiagram Cat K r).transOf X k = [] := by
    unfold RibbonDiagram.transOf
    by_cases hX : X < Cat.n0 r.program
    · have hk : ¬ k < (Record.descR Cat K r X).length := fun hk => h ⟨hX, hk⟩
      simp [Record.ribbonDiagram, List.getD_eq_getElem?_getD, hX, hk]
    · simp [Record.ribbonDiagram, List.getD_eq_getElem?_getD, hX]
  simp [RibbonDiagram.trV, ht, RibbonDiagram.prodF]

theorem trV_leafValsF_mem (X k : ℕ) :
    (Record.ribbonDiagram Cat K r).trV (leafValsF Cat K r TL hτ code) X k ∈ pairWords Cat K r TL hτ code := by
  by_cases h : X < Cat.n0 r.program ∧ k < (Record.descR Cat K r X).length
  · rw [trV_rd _ h.1 h.2]
    have e : leafValsF Cat K r TL hτ code (jointCode X k) = fun y => Record.jointVal Cat K r TL hτ code y X k := by
      funext y
      exact leafVals_joint Cat K r TL hτ code y X k
    rw [e]
    exact jointVal_word htr hcov hpassT hleafU hE hspec h.1 h.2
  · rw [trV_rd_of_not _ h]
    exact (pairWords Cat K r TL hτ code).one_mem

omit htr hcov hpassT hleafU hE hspec in
theorem eval_aOcc (y : List (Fin d)) (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    (Record.ribbonDiagram Cat K r).aOcc (leafValsF Cat K r TL hτ code) Y s o y =
      (Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) Y s o :=
  (aOcc_map (Pi.evalMonoidHom (fun _ : List (Fin d) => RT.Perms ⋊[actHom hτ.act hτ.mul] G) y)
    (leafValsF Cat K r TL hτ code) s Y o).symm

omit htr hcov hpassT hleafU hE hspec in
theorem eval_bSlot (y : List (Fin d)) (Y c ch : ℕ) :
    (Record.ribbonDiagram Cat K r).bSlot (leafValsF Cat K r TL hτ code) Y c ch y =
      (Record.ribbonDiagram Cat K r).bSlot (Record.leafVals Cat K r TL hτ code y) Y c ch :=
  (bSlot_map (Pi.evalMonoidHom (fun _ : List (Fin d) => RT.Perms ⋊[actHom hτ.act hτ.mul] G) y)
    (leafValsF Cat K r TL hτ code) Y c ch).symm

omit htr hcov hpassT hleafU hE hspec in
theorem eval_wLeaf (y : List (Fin d)) (Y : ℕ) :
    (Record.ribbonDiagram Cat K r).wLeaf (leafValsF Cat K r TL hτ code) Y y =
      (Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code y) Y :=
  (wLeaf_map (Pi.evalMonoidHom (fun _ : List (Fin d) => RT.Perms ⋊[actHom hτ.act hτ.mul] G) y)
    (leafValsF Cat K r TL hτ code) Y).symm

/-- **The bijection `a_o` of every occurrence of Lemma 14.47 is a word in the leaves of the root** (Lemma 14.54 (ML3),
"in particular"). -/
theorem recordWords_aOcc (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    PairWord Cat K r TL hτ code
      (fun y => (Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) Y s o) := by
  have h := aOcc_mem (pairWords Cat K r TL hτ code) (leafValsF Cat K r TL hτ code)
    (trV_leafValsF_mem htr hcov hpassT hleafU hE hspec) s Y o
  obtain ⟨V, hV⟩ := h
  exact ⟨V, fun y => by dsimp only; rw [← eval_aOcc]; exact hV y⟩

/-- **The bijections `b₁`, `b₂`, `b` of the slots of Lemma 14.47 are words in the leaves of the root** (Lemma 14.54
(ML3), "in particular"). -/
theorem recordWords_bSlot (Y c ch : ℕ) :
    PairWord Cat K r TL hτ code
      (fun y => (Record.ribbonDiagram Cat K r).bSlot (Record.leafVals Cat K r TL hτ code y) Y c ch) := by
  have h := bSlot_mem (pairWords Cat K r TL hτ code) (leafValsF Cat K r TL hτ code)
    (trV_leafValsF_mem htr hcov hpassT hleafU hE hspec) Y c ch
  obtain ⟨V, hV⟩ := h
  exact ⟨V, fun y => by dsimp only; rw [← eval_bSlot]; exact hV y⟩

/-- **The bijection of a leaf of the program of Lemma 14.47 (moving the label at the start of its run) is a word in
the leaves of the root** (Lemma 14.54 (ML3), "in particular"), when the chain from the start of its run is a chain of
`D⁺`. -/
theorem recordWords_wLeaf (Y : ℕ)
    (hst : (Record.ribbonDiagram Cat K r).descOf Y ≠ [] → ∃ x x',
      Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x
        (Record.startSteps Cat K r Y) x') :
    PairWord Cat K r TL hτ code
      (fun y => (Record.ribbonDiagram Cat K r).wLeaf (Record.leafVals Cat K r TL hτ code y) Y) := by
  by_cases hd : (Record.ribbonDiagram Cat K r).descOf Y = []
  · exact ⟨1, fun y => by simp [RibbonDiagram.wLeaf, hd]⟩
  · obtain ⟨hY, -, -, -⟩ := descOf_rd_ne_nil hd
    obtain ⟨x, x', hch⟩ := hst hd
    have hs : (Record.ribbonDiagram Cat K r).stTrV (leafValsF Cat K r TL hτ code) Y ∈ pairWords Cat K r TL hτ code := by
      rw [stTrV_rd _ hY]
      have e : leafValsF Cat K r TL hτ code (startCode Y) =
          fun y => Record.startVal Cat K TL hτ code r y (Record.startSteps Cat K r Y) := by
        funext y
        exact leafVals_start Cat K r TL hτ code y Y
      rw [e]
      exact startVal_word htr hcov hpassT hleafU hE hspec _ x x' hch
    have h := wLeaf_mem (pairWords Cat K r TL hτ code) (leafValsF Cat K r TL hτ code)
      (trV_leafValsF_mem htr hcov hpassT hleafU hE hspec) Y hs
    obtain ⟨V, hV⟩ := h
    exact ⟨V, fun y => by dsimp only; rw [← eval_wLeaf]; exact hV y⟩

end SymPlGH.Paper.MovingNames
