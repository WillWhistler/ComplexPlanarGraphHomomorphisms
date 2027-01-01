module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberTables
public import SymPlGH.Evaluation.Odd.Record.ColourCodes
public import SymPlGH.Evaluation.Odd.Record.Cut.CutMemberPer

/-!
# The pieces of the tables of the cut members at the word of pieces of a shaped input

See Section 15.

The vector tables of the comb of a word with one label as a program (`MemberProg.vtabOneProgram`); the input of the tables of
the members (`MemberProg.TabIn`, `MemberProg.tabInBits`); the enumeration of the members of the canonical family as in
`familyIndex` (`flatMap_expVectors_eq_familyIndex`), with the single exponent vector at the empty word
(`familyIndex_bound_zero`); the tables of a list of members from the tables of each member in a corner family of its own
(`exists_tables_ofFn`); and the entries at the empty word of pieces, where every member is a constant and the tables
are fixed tables of the family of projected coordinate vectors (`coordFam`, `entries_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput physTreeInputBits)
open RecordDatum JoinProg KeyProg CombProg CheckProgram

local notation "NL" => listBitEncoding natBitEncoding
local notation "PL" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

namespace MemberProg

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws) {d : ℕ}
  (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (i₀ : Fam.ι) (K : ℕ)

local notation "VT" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding
  (Presentation.bitEncoding (recPres L)))))

/-- The vector tables of the comb of a word with one label, from the label and the pairs of the word. -/
def vtabOneProgram : Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (VTab L.K) (prodBitEncoding PL PL) VT :=
  (projectFirst VT labelsBits).comp ((projectSecond _ (prodBitEncoding VT labelsBits)).comp
    ((projectFirst (nodeValBits (recPres L)) (CombExt.combEBits (recPres L))).comp
      ((rootP V xs Fam eι i₀ (d := d) K).comp
        ((projectSecond PL PL).fanout ((singletonFramedList PL).comp (projectFirst PL PL))))))

/-- Running the one-vertex table program gives the vertex table component of the root function at a
single label. -/
theorem vtabOneProgram_run (ℓ prs : List (ℕ × ℕ)) :
    (vtabOneProgram V xs Fam eι i₀ (d := d) K).run (ℓ, prs) = (rootF V xs Fam eι i₀ (d := d) K prs [ℓ]).1.2.1 := by
  simp only [vtabOneProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    singletonFramedList_run, rootP_run]

variable (P : PhaseRecipe R laws) {dc : ℕ} (pc : R.Perms → Fin dc) (hpc : Function.Injective pc)

/-- The input of the tree format. -/
abbrev RawIn :=
  PhysTreeInput (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
    (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size

/-- The encoding of the input of the tree format. -/
abbrev rawBits : BitEncoding (RawIn P pc hpc) :=
  physTreeInputBits (F := (R.recordTreeEncodingV laws P pc hpc R.slotAct).frame)
    (R.recordTreeEncodingV laws P pc hpc R.slotAct).T P.spinors.size

/-- The input of the tables: the input of the tree format with the two lists of basis indices, and the labels. -/
abbrev TabIn := (RawIn P pc hpc × (List ℕ × List ℕ)) × List (List (ℕ × ℕ))

/-- The encoding of the input of the tables. -/
abbrev tabInBits : BitEncoding (TabIn P pc hpc) :=
  prodBitEncoding (prodBitEncoding (rawBits P pc hpc) (prodBitEncoding NL NL)) labelsBits

end MemberProg

/-! ## The exponent vectors at the bound zero -/

/-- With exponent bound zero, the only exponent vector is zero. -/
theorem expVectors_bound_zero : ∀ t : ℕ, expVectors 0 t = [fun _ => 0]
  | 0 => by
    rw [expVectors]
    exact congrArg (· :: []) (funext fun i => i.elim0)
  | t + 1 => by
    rw [expVectors, expVectors_bound_zero t]
    have h : (Fin.cons (0 : ℕ) (fun _ : Fin t => (0 : ℕ)) : Fin (t + 1) → ℕ) = fun _ => 0 :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    simp [h]

/-- With exponent bound zero, the family index pairs the zero exponent vector with each flag
function. -/
theorem familyIndex_bound_zero {C : Type} (t : ℕ) (bs : List (C → Bool)) :
    familyIndex t 0 bs = bs.map fun b => ((fun _ => 0), b) := by
  simp [familyIndex, expVectors_bound_zero]

/-- **The enumeration of the members**: the exponent lists, each with the class codes of every transposition
variant, in the order of `familyIndex`. -/
theorem flatMap_expVectors_eq_familyIndex {C α : Type} [Fintype C] (t N : ℕ) (bs : List (C → Bool))
    (code : C → ℕ) (F : List ℕ → List ℕ → α) :
    ((expVectors N t).map List.ofFn).flatMap (fun ks => (bs.map (swCodes code)).map fun sw => F sw ks) =
      (familyIndex t N bs).map fun nb => F (swCodes code nb.2) (List.ofFn nb.1) := by
  simp [familyIndex, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

namespace VerificationData
open VerShared (classAverageOp opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The tables of a list of members -/

/-- **The tables of a list of members from the tables of each member** in a corner family of its own. -/
theorem exists_tables_ofFn {w : List (Fin R.letters)} {X Y : Type} (fam : List X) (cm : X → Y)
    (act' : Y → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (𝔇 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (vs : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)) (out : X → CapRead.ReadIn L.K)
    (h : ∀ nb ∈ fam, ∃ (k : ℕ) (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
      IsCornerFamily laws 𝔇 g ∧ out nb = ((semTab R g [act' (cm nb), 1], 1), vTab R g vs)) :
    ∃ (ks : Fin ((fam.map cm).map act').length → ℕ)
      (gs : ∀ j, Fin (ks j) → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
      (∀ j, IsCornerFamily laws 𝔇 (gs j)) ∧
        fam.map out = List.ofFn fun j =>
          ((semTab R (gs j) [((fam.map cm).map act').get j, 1], 1), vTab R (gs j) vs) := by
  have h' : ∀ (n : ℕ) (hn : n < fam.length), ∃ (k : ℕ)
      (g : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K),
      IsCornerFamily laws 𝔇 g ∧ out fam[n] = ((semTab R g [act' (cm fam[n]), 1], 1), vTab R g vs) :=
    fun n hn => h _ (List.getElem_mem hn)
  choose kf gf hgf hout using h'
  refine ⟨fun j => kf j.val (by simpa using j.isLt), fun j => gf j.val (by simpa using j.isLt),
    fun j => hgf _ _, ?_⟩
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_ofFn, hout n (by simpa using h₁)]
  simp only [List.get_eq_getElem, List.getElem_map]

/-! ## The empty word -/

section EmptyWord

variable (W : VerificationData R laws) {C : Type} [Fintype C] [DecidableEq C] {letterOf : C → Fin W.pieces}

/-- **The corner family of a word** of the projected right-linear maps of the coordinate vectors, numbered. -/
def coordFam (U : List (Fin W.pieces)) (D : W.NMor [] U) :
    Fin (Fintype.card (R.Reg × WordIdx R.letterDim (U.map W.base))) →
      Matrix (R.Reg × WordIdx R.letterDim (U.map W.base)) (R.Reg × Unit) L.K :=
  fun j => W.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map W.base))
    (Pi.single ((Fintype.equivFin _).symm j) 1)

/-- The state matrices of the cut members of a word, with coordinates those of the class average,
form a corner family. -/
theorem isCornerFamily_coordFam (hM : W.ActMul) (U : List (Fin W.pieces)) (cls : Fin U.length → C)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (D : W.NMor [] U)
    (hD : D.ω = opCoords U (W.classAverageOp U cls)) :
    IsCornerFamily laws (W.stateMat U D) (W.coordFam U D) := by
  obtain ⟨h₁, h₂⟩ := leaf_family hM U cls hcls D hD
  refine ⟨fun j => h₁ _, fun X hX => ?_⟩
  have hr : Set.range (W.coordFam U D) = Set.range fun p =>
      W.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map W.base)) (Pi.single p 1) :=
    (Fintype.equivFin (R.Reg × WordIdx R.letterDim (U.map W.base))).symm.surjective.range_comp fun p =>
      W.stateMat U D * RightLinVec.extend laws (wordPassage (R.refPassage laws) (U.map W.base)) (Pi.single p 1)
  rw [hr]
  exact h₂ X hX

/-- The class map of the empty word. -/
def nilCls : Fin ([] : List (Fin W.pieces)).length → C := fun i => i.elim0

/-- **The corner of the empty word.** -/
def nilCorner : W.NMor [] [] :=
  Classical.choose (W.cornerFacts [] C (W.nilCls (C := C)) (fun i => i.elim0) (VerComp.liveWord_nil _))

/-- The coordinates of the empty corner are those of the class average on the empty word. -/
theorem nilCorner_ω :
    (W.nilCorner (C := C)).ω = opCoords (V := W.toShared) [] (W.classAverageOp [] (W.nilCls (C := C))) :=
  Classical.choose_spec (W.cornerFacts [] C (W.nilCls (C := C)) (fun i => i.elim0) (VerComp.liveWord_nil _))

variable (gens : List (W.ColouredGen C letterOf))

/-- **The member of the empty word** with the transposition variant `b`. -/
def nilMember (b : C → Bool) : R.OMap (R.jflat W.base []) (R.jflat W.base []) :=
  ((W.canonicalPlacement [] (W.nilCls (C := C)) gens ((fun _ => 0), b)).map
    fun m => (W.cornerCut (W.nilCorner (C := C)) m).1).getD 0

/-- The tables of the members of the empty word. -/
def nilTabs (bs : List (C → Bool)) : List (Tab L.K × ℕ) :=
  bs.map fun b => (semTab R (W.coordFam [] (W.nilCorner (C := C)))
    [atUnit (R.regAlgebra laws) (act laws W.pass [] (W.nilMember gens b)), 1], 1)

/-- The vector block of the empty word. -/
def nilVBlk : List (List (List L.K)) := vBlk R (W.coordFam [] (W.nilCorner (C := C))) (ambVec laws [] [])

/-- **The entries at the empty word**: the tables of the members at the empty word, for every list of labels. -/
theorem entries_nil (hM : W.ActMul) (gens : List (W.ColouredGen W.Colour W.colourLetter)) (bs : List (W.Colour → Bool))
    (sx sy : WordIdx W.spin []) (D : W.NMor [] [])
    (hD : D.ω = opCoords (V := W.toShared) [] (W.classAverageOp [] (W.colourOf [] sx sy)))
    (labs : List (List (ℕ × ℕ))) :
    ∃ (ks : Fin ((cutMembers W gens bs [] (W.colourOf [] sx sy) D).map
          fun m => atUnit (R.regAlgebra laws) (act laws W.pass [] m)).length → ℕ)
      (gs : ∀ j, Fin (ks j) → Matrix (R.Reg × WordIdx R.letterDim (([] : List (Fin W.pieces)).map W.base))
        (R.Reg × Unit) L.K),
      (∀ j, IsCornerFamily laws (W.stateMat [] D) (gs j)) ∧
      (W.nilTabs gens bs).map (fun e => (e, labs.map fun _ => W.nilVBlk (C := W.Colour))) =
        List.ofFn fun j => ((semTab R (gs j) [((cutMembers W gens bs [] (W.colourOf [] sx sy) D).map
            fun m => atUnit (R.regAlgebra laws) (act laws W.pass [] m)).get j, 1], 1),
          vTab R (gs j) (labs.map (ambVec laws (([] : List (Fin W.pieces)).map W.base)))) := by
  have hcls : W.colourOf [] sx sy = W.nilCls := funext fun i => i.elim0
  have hDD : D = W.nilCorner (C := W.Colour) :=
    NMor.ω_injective (hD.trans (by rw [hcls]; exact (W.nilCorner_ω (C := W.Colour)).symm))
  subst hDD
  rw [hcls]
  have hrun : (W.nilTabs gens bs).map (fun e => (e, labs.map fun _ => W.nilVBlk (C := W.Colour))) =
      (familyIndex gens.length ([] : List (Fin W.pieces)).length bs).map fun nb =>
        ((semTab R (W.coordFam [] (W.nilCorner (C := W.Colour)))
          [atUnit (R.regAlgebra laws) (act laws W.pass [] (W.nilMember gens nb.2)), 1], 1),
          labs.map fun _ => W.nilVBlk (C := W.Colour)) := by
    rw [List.length_nil, familyIndex_bound_zero, List.map_map, nilTabs, List.map_map]
    rfl
  rw [hrun]
  refine exists_tables_ofFn _ _ (fun m => atUnit (R.regAlgebra laws) (act laws W.pass [] m)) _ _ _
    fun nb hnb => ⟨_, W.coordFam [] (W.nilCorner (C := W.Colour)),
      W.isCornerFamily_coordFam hM [] W.nilCls (fun i => i.elim0) _ (W.nilCorner_ω (C := W.Colour)), ?_⟩
  rw [List.length_nil, familyIndex_bound_zero] at hnb
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hnb
  refine Prod.ext rfl ?_
  simp only [vTab, List.map_map]
  rfl

end EmptyWord

end VerificationData

end SymPlGH.Evaluation.Odd.Record
