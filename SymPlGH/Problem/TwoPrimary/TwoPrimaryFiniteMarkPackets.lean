module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOddVertexPackets
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFiniteTableRead
public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffineProductCosetRows

/-!
# Finite tables on the original two-sorted graph sites
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Medial FiniteNetworkCyclicSmith
open scoped Classical

abbrev N_twoPrimaryFiniteMarkPackets := natBitEncoding
abbrev U_twoPrimaryFiniteMarkPackets := unaryNatBitEncoding
abbrev Context_twoPrimaryFiniteMarkPackets := prodBitEncoding U_twoPrimaryFiniteMarkPackets U_twoPrimaryFiniteMarkPackets
abbrev TwoPrimaryFiniteMarkPackets.Position := prodBitEncoding N_twoPrimaryFiniteMarkPackets N_twoPrimaryFiniteMarkPackets
open TwoPrimaryFiniteMarkPackets
abbrev WordBits_twoPrimaryFiniteMarkPackets (labels : ℕ) := listBitEncoding (finBitEncoding labels)
abbrev TwoPrimaryFiniteMarkPackets.SiteBits (labels : ℕ) := prodBitEncoding N_twoPrimaryFiniteMarkPackets (prodBitEncoding U_twoPrimaryFiniteMarkPackets (WordBits_twoPrimaryFiniteMarkPackets labels))
abbrev Rows_twoPrimaryFiniteMarkPackets := fixedProductFiniteTableRowsBits

variable {A : Type*} [AddCommGroup A] (C : FixedAffineProductPresentation A)
  {d : ℕ} (Q : SymPlGH.Statement.Presentation d)

abbrev TableBits := listBitEncoding (listBitEncoding Q.bitEncoding)

/-- The finite table packet of an edge block between two sites. -/
def finiteEdgeTable (block : Fin d → Fin d → Q.K) (left right : ℕ) :
    FixedProductFiniteTablePacket Q :=
  ([],((left,right),List.ofFn fun a => List.ofFn (block a)))

/-- An edge packet retains its original ordered pair of endpoints. -/
def finiteEdgeTableProgram (block : Fin d → Fin d → Q.K) :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) (FixedProductFiniteTablePacket Q)
      (prodBitEncoding Context_twoPrimaryFiniteMarkPackets Position) (fixedProductFiniteTableBits Q) := by
  let bits := prodBitEncoding Context_twoPrimaryFiniteMarkPackets Position
  let shore := projectFirst Context_twoPrimaryFiniteMarkPackets Position
  let atEdge := projectSecond Context_twoPrimaryFiniteMarkPackets Position
  let left := (projectFirst N_twoPrimaryFiniteMarkPackets N_twoPrimaryFiniteMarkPackets).comp atEdge
  let right := add.comp ((unaryToBinary.comp ((projectSecond U_twoPrimaryFiniteMarkPackets U_twoPrimaryFiniteMarkPackets).comp shore)).fanout
    ((projectSecond N_twoPrimaryFiniteMarkPackets N_twoPrimaryFiniteMarkPackets).comp atEdge))
  exact (constant bits Rows_twoPrimaryFiniteMarkPackets []).fanout
    ((left.fanout right).fanout
      (constant bits (TableBits Q) (List.ofFn fun a => List.ofFn (block a))))

/-- The edge table program writes the finite edge table between the two numbered endpoints. -/
theorem finiteEdgeTableProgram_run (block : Fin d → Fin d → Q.K)
    (width leftCount : ℕ) (ends : ℕ × ℕ) :
    (finiteEdgeTableProgram Q block).run ((width,leftCount),ends) =
      finiteEdgeTable Q block ends.1 (leftCount+ends.2) := by
  simp [finiteEdgeTableProgram,finiteEdgeTable]

/-- The finite table packet of a vertex table at a site. -/
def finiteVertexTable (table : Fin d → Q.K) (rows : List NumericRow) (index : ℕ) :
    FixedProductFiniteTablePacket Q :=
  (fixedProductScopeRows (fixedProductGraphVertexScope C index) rows,
    ((index,index),List.ofFn fun a : Fin d => List.ofFn fun _ : Fin d => table a))

/-- Select the table once per source vertex and place its existing
affine equations at that vertex's numeric factor block. -/
def finiteVertexTableProgram {labels choices : ℕ} (right : Bool)
    (choose : Program (List (Fin labels)) (Fin choices) (WordBits_twoPrimaryFiniteMarkPackets labels) (finBitEncoding choices))
    (rows : Fin choices → List NumericRow) (table : Fin choices → Fin d → Q.K) :
    Program ((ℕ × ℕ) × (ℕ × (ℕ × List (Fin labels)))) (FixedProductFiniteTablePacket Q)
      (prodBitEncoding Context_twoPrimaryFiniteMarkPackets (SiteBits labels)) (fixedProductFiniteTableBits Q) := by
  let context := projectFirst Context_twoPrimaryFiniteMarkPackets (SiteBits labels)
  let site := projectSecond Context_twoPrimaryFiniteMarkPackets (SiteBits labels)
  let leftCount := (projectSecond U_twoPrimaryFiniteMarkPackets U_twoPrimaryFiniteMarkPackets).comp context
  let original := (projectFirst N_twoPrimaryFiniteMarkPackets (prodBitEncoding U_twoPrimaryFiniteMarkPackets (WordBits_twoPrimaryFiniteMarkPackets labels))).comp site
  let index := if right then add.comp ((unaryToBinary.comp leftCount).fanout original) else original
  let word := (projectSecond U_twoPrimaryFiniteMarkPackets (WordBits_twoPrimaryFiniteMarkPackets labels)).comp ((projectSecond N_twoPrimaryFiniteMarkPackets (prodBitEncoding U_twoPrimaryFiniteMarkPackets (WordBits_twoPrimaryFiniteMarkPackets labels))).comp site)
  let choice := choose.comp word
  let support := (fixedProductScopeRowsProgram.comp
    (((fixedProductGraphVertexScopeProgram C).comp index).fanout
      ((ofFiniteDomain (finBitEncoding choices) Rows_twoPrimaryFiniteMarkPackets rows).comp choice)))
  let data := (ofFiniteDomain (finBitEncoding choices) (TableBits Q)
    (fun c => List.ofFn fun a : Fin d => List.ofFn fun _ : Fin d => table c a)).comp choice
  exact support.fanout ((index.fanout index).fanout data)

/-- The vertex table program writes the finite vertex table of the chosen table at the numbered
    vertex. -/
theorem finiteVertexTableProgram_run {labels choices : ℕ} (right : Bool)
    (choose : Program (List (Fin labels)) (Fin choices) (WordBits_twoPrimaryFiniteMarkPackets labels) (finBitEncoding choices))
    (rows : Fin choices → List NumericRow) (table : Fin choices → Fin d → Q.K)
    (width leftCount vertex degree : ℕ) (word : List (Fin labels)) :
    (finiteVertexTableProgram C Q right choose rows table).run ((width,leftCount),vertex,degree,word) =
      finiteVertexTable C Q (table (choose.run word)) (rows (choose.run word))
        (if right then leftCount+vertex else vertex) := by
  cases right <;> simp [finiteVertexTableProgram,finiteVertexTable]

/-- Reading the finite edge table at an assignment gives the block entry at the endpoint colours. -/
theorem finiteEdgeTable_read {vertices : ℕ} (block : Fin d → Fin d → Q.K)
    (a : Fin vertices → Fin d) (u v : Fin vertices) :
    fixedProductFiniteTableRead Q (List.ofFn fun i => (a i).val)
      (finiteEdgeTable Q block u.val v.val) = block (a u) (a v) := by
  simp [fixedProductFiniteTableRead,finiteEdgeTable,u.isLt,v.isLt,(a u).isLt,(a v).isLt]

/-- Reading the finite vertex table at an assignment gives the table value at the vertex colour. -/
theorem finiteVertexTable_read {vertices : ℕ} (table : Fin d → Q.K) (rows : List NumericRow)
    (a : Fin vertices → Fin d) (v : Fin vertices) :
    fixedProductFiniteTableRead Q (List.ofFn fun i => (a i).val)
      (finiteVertexTable C Q table rows v.val) = table (a v) := by
  simp [fixedProductFiniteTableRead,finiteVertexTable,v.isLt,(a v).isLt]

/-- Pull the checked local rows back to the actual column positions in
the flattened assignment. -/
theorem finiteVertexTable_support {vertices : ℕ} (table : Fin d → Q.K) (rows : List NumericRow)
    (basis : Fin d ≃ A) (a : Fin vertices → Fin d) (v : Fin vertices)
    (valid : ∀ row ∈ rows, RowValid C.commonModulus C.factorCount row)
    (reads : ∀ colour, SystemSolution C.commonModulus (C.factorCount,rows)
      (C.stateRow (basis colour)) ↔ table colour ≠ 0) :
    SystemSolution C.commonModulus (vertices*C.factorCount,(finiteVertexTable C Q table rows v.val).1)
      (C.encodeLabelWord basis (List.ofFn fun i => (a i).val)) ↔ table (a v) ≠ 0 := by
  have canon := C.physical_emptySystemSolution basis a rfl
  have scopeSize := fixedProductGraphVertexScope_length C v.val
  change SystemSolution C.commonModulus
    (vertices*C.factorCount,fixedProductScopeRows (fixedProductGraphVertexScope C v.val) rows) _ ↔ _
  rw [fixedProductScopeRows_solution_iff C.commonModulus _ _ _ _ C.commonPositive
    (fixedProductGraphVertexScope_lt C vertices v) (by simpa only [scopeSize] using valid) canon.2.1 canon.2.2.1,
    scopeSize,fixedProductGraphVertexScope_encodedLabels C basis a v]
  exact reads (a v)

/-- A finite-group unary table has exact affine rows at the
palette's scaled coordinates. An identically zero table prints an
inconsistent equation over the same fixed modulus. -/
theorem exists_finiteVertexTableRows [Finite A] (wide : 1 < C.commonModulus)
    (table : Fin d → Q.K) (basis : Fin d ≃ A)
    (embedding : Q.K →+* ℂ)
    (easy : GroupCopyEasyMark (fun a => embedding (table (basis.symm a)))) :
    ∃ rows : List NumericRow, (∀ row ∈ rows, RowValid C.commonModulus C.factorCount row) ∧
      ∀ colour, SystemSolution C.commonModulus (C.factorCount,rows)
        (C.stateRow (basis colour)) ↔ table colour ≠ 0 := by
  have : Fact (1 < C.commonModulus) := ⟨wide⟩
  rcases easy with zero | existsCert
  · let rows : List NumericRow := [([],1)]
    refine ⟨rows,?_ ,fun colour => ?_⟩
    · intro row present
      have equal : row = ([],1) := by simpa only [rows,List.mem_singleton] using present
      subst row
      exact ⟨wide,by simp⟩
    · have vanish : table colour = 0 := embedding.injective (by
        simpa only [Equiv.symm_apply_apply,Pi.zero_apply,map_zero] using congrFun zero (basis colour))
      constructor
      · intro solution
        have test := ((systemSolution_iff_linearRows C.commonModulus _ _).mp solution).2.2.2
          ([],1) (List.mem_cons_self ..)
        have failed : (0 : ZMod C.commonModulus) = 1 := by
          simpa only [linearRowValue,List.map_nil,List.sum_nil,Nat.cast_one] using test
        exact (zero_ne_one failed).elim
      · intro contrary
        exact (contrary vanish).elim
  · let cert := Classical.choice existsCert
    obtain ⟨rows,valid,reads⟩ := C.exists_stateRow_cosetSystem cert.subgroup cert.shift
    refine ⟨rows,valid,fun colour => (reads _).trans ((cert.support_iff _).symm.trans ?_)⟩
    simp only [Equiv.symm_apply_apply,ne_eq,map_eq_zero_iff embedding embedding.injective]

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
