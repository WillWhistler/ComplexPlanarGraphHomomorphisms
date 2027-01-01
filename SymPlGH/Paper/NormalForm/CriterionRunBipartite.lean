module

public import SymPlGH.Paper.NormalForm.HardnessBipartiteConverse
public import SymPlGH.Paper.NormalForm.CriterionFP
public import SymPlGH.Paper.BlocksBipartite

/-!
# A bipartite block in normal form is in FP or `#P`-hard by the type of its Hadamard part

The sorted-mode counterpart of `CriterionRun`. For a complete bipartite block
in bipartite normal form the structural reduction passes on both shores, the
zero sheet of the reduced presentation of the lift is a periodic lift with
transfers both ways to the block, and its type is the type of the Hadamard
part of the form (Theorem B, Corollary 4.6, Theorem 25.5 and Section 47). By
Theorem C the block is in FP when the Hadamard part has finite type and
`#P`-hard otherwise. For a block of the support with two sides this is read
through the bipartite double of the rectangular matrix between the sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Assembly
open SymPlGH.Paper.Choices SymPlGH.FiniteType

/-- A reduced presentation carries over to an equal table, with the type of its
zero sheet. -/
theorem exists_sortedSheet_of_eq {m n : ℕ} {D D' : Fin m → Fin n → ℂ} (h : D = D')
    (G : GridPresentation D) (red : G.Reduced) :
    ∃ G' : GridPresentation D', G'.Reduced ∧
      (SortedFRT (G'.sheet (fun _ => false) fun _ => false) ↔
        SortedFRT (G.sheet (fun _ => false) fun _ => false)) := by
  subst h
  exact ⟨G, red, Iff.rfl⟩

/-- The zero sheet of a sorted edge has finite raw type exactly when the sheet
of its presentation at the zero words has. -/
theorem zeroSheet_frt_iff_sorted {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.sorted F B).entry) :
    (EdgeProblem.zeroSheet (.sorted F B) G).FRT ↔
      SortedFRT (G.sheet (fun _ => false) fun _ => false) := by
  change SortedFRT (Matrix.of fun i j => B (EdgeProblem.zeroRow (S := .sorted F B) G i)
    (EdgeProblem.zeroCol (S := .sorted F B) G j)) ↔ _
  refine (sortedFRT_map_iff _ F.complexEmbedding).symm.trans ?_
  exact sortedFRT_submatrix_iff (G.sheet (fun _ => false) fun _ => false) (Fintype.equivFin _).symm
    (Fintype.equivFin _).symm

namespace BipartiteNormalForm

variable {l r : ℕ}

/-- **The sheet of a bipartite block in normal form**: a periodic lift, with
transfers both ways to the block, whose finite type is that of the Hadamard
part of the form for any admissible multiplicities. -/
theorem exists_sheet (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) :
    ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), (EdgeProblem.sorted F B₀).IsSheet ∧
      Transfers (.sorted F B) (.sorted F B₀) ∧
      ∀ {n : Fin Fb.rowTwins → ℕ} {n' : Fin Fb.colTwins → ℕ}, Fb.RowAdmissible n →
        Fb.ColAdmissible n' →
        (SymPlGH.Paper.FiniteTypeBlock (Fb.hadamardPart n n') ↔
          (EdgeProblem.sorted F B₀).FRT) := by
  classical
  have hl : 0 < l := Fb.rows_pos
  have hr : 0 < r := Fb.cols_pos
  have hA : ∀ x y, F.intoQbar (B x y) ≠ 0 := Fb.entry_ne_zero
  have zeroFree : ∀ i j, B i j ≠ 0 := fun i j h => hA i j (by rw [h, map_zero])
  obtain ⟨B', zf, sp, toSpecial, hpur⟩ := exists_sortedPurification F B zeroFree
  have pass := Fb.m1Pass_of_purification qbarι hpur
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted F B').entry hl hr zf sp
  let I : SortedLift.Input l r := ⟨F, B', hl, hr, zf, sp, pass.2⟩
  obtain ⟨lifted, toLift, -⟩ := sortedLift_atPower I k power pass.1
  let R : Run fun x y => qbarι (F.intoQbar (B x y)) :=
    ⟨(EdgeProblem.sorted F B').entry, hpur, Choices.SortedLift.liftData I k power⟩
  obtain ⟨-, G0, red0⟩ := (run_passes_iff_hasBipartiteNormalForm hl hr hA R).2 ⟨Fb⟩
  obtain ⟨G, red, hGG⟩ :=
    exists_sortedSheet_of_eq (Choices.SortedLift.liftData_table I k power) G0 red0
  have sheet := EdgeProblem.zeroSheet_isSheet (I.lift k) G lifted trivial
  have toSheet : Transfers (I.lift k) (EdgeProblem.zeroSheet (I.lift k) G) :=
    ⟨zeroSheetForward _ G lifted trivial red, zeroSheetReverse _ G lifted trivial red⟩
  obtain ⟨W⟩ := nonempty_bipartiteRunWitness hl hr hA Fb
  let B₀ := fun i j => (I.liftPres k 0).block (EdgeProblem.zeroRow (S := I.lift k) G i)
    (EdgeProblem.zeroCol (S := I.lift k) G j)
  refine ⟨_, _, B₀, sheet, (toSpecial.trans toLift).trans toSheet, fun {n n'} hn hn' => ?_⟩
  rw [W.finiteTypeBlock_iff hn hn', Run.sortedFRT_sheet_iff hl hr W.run R W.pass W.presentation G0
    W.reduced red0 W.rowWord W.colWord (fun _ => false) (fun _ => false)]
  exact hGG.symm.trans (zeroSheet_frt_iff_sorted F (I.liftPres k 0).block G).symm

/-- **A bipartite block in normal form is in FP when its Hadamard part has
finite type and `#P`-hard otherwise**, read through its bipartite double. -/
theorem fp_and_hard (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) {n : Fin Fb.rowTwins → ℕ}
    {n' : Fin Fb.colTwins → ℕ} (hn : Fb.RowAdmissible n) (hn' : Fb.ColAdmissible n') :
    (SymPlGH.Paper.FiniteTypeBlock (Fb.hadamardPart n n') →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (¬ SymPlGH.Paper.FiniteTypeBlock (Fb.hadamardPart n n') →
        IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) := by
  obtain ⟨l₀, r₀, B₀, sheet, tr, hT⟩ := exists_sheet F B Fb
  refine ⟨fun ft => (SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B).1
    (tr.1 (SymPlGH.Paper.FiniteType.fp_of_sheet_frt sheet ((hT hn hn').1 ft))), fun nft => ?_⟩
  by_contra nh
  exact nft ((hT hn hn').2 (SymPlGH.Hardness.Sorted.sortedNecessity F B₀ sheet fun hard =>
    nh ((SymPlGH.Paper.isTuringHard_member_sorted F B).1 (tr.2 hard))))

variable {L R L' R' : Type} {A : L → R → Qbar}

/-- A bipartite normal form read through bijections of the rows and of the
columns. -/
def comap (eL : L' ≃ L) (eR : R' ≃ R) (F : BipartiteNormalForm A) :
    BipartiteNormalForm (fun i j => A (eL i) (eR j)) :=
  { F with
    rowColour := eL.trans F.rowColour
    colColour := eR.trans F.colColour
    entry := fun s a k s' a' k' => by
      have h := F.entry s a k s' a' k'
      simpa only [Equiv.symm_trans_apply, Equiv.apply_symm_apply] using h }

theorem comap_hadamardPart (eL : L' ≃ L) (eR : R' ≃ R) (F : BipartiteNormalForm A)
    (n : Fin F.rowTwins → ℕ) (n' : Fin F.colTwins → ℕ) :
    (F.comap eL eR).hadamardPart n n' = F.hadamardPart n n' := rfl

end BipartiteNormalForm

/-! ### Blocks of the support with two sides -/

variable {q : ℕ}

section Sides

variable (P : Presentation q) (x : Fin q) (side : supportBlock P.denotation.table x → Bool)

/-- The side of a colour of the presentation of a block. -/
def blockSide (i : Fin (Fintype.card (SubsetColour q (blockColours P x)))) : Bool :=
  side (blockEquiv P x i)

/-- The rows of the rectangular part of the block, as colours of the block. -/
def blockRowEquiv : Fin (bipartiteShoreSize (blockSide P x side) false) ≃
    {a : supportBlock P.denotation.table x // side a = false} :=
  (Fintype.equivFin {c // blockSide P x side c = false}).symm.trans
    (Equiv.subtypeEquiv (blockEquiv P x) fun _ => Iff.rfl)

/-- The columns of the rectangular part of the block, as colours of the block. -/
def blockColEquiv : Fin (bipartiteShoreSize (blockSide P x side) true) ≃
    {a : supportBlock P.denotation.table x // side a = true} :=
  (Fintype.equivFin {c // blockSide P x side c = true}).symm.trans
    (Equiv.subtypeEquiv (blockEquiv P x) fun _ => Iff.rfl)

end Sides

/-- With zero entries inside each side and a bipartite normal form between
the sides, the entries of the presentation of a block vanish exactly inside the
sides. -/
theorem blockSide_support (P : Presentation q) (x : Fin q)
    (side : supportBlock P.denotation.table x → Bool)
    (zero : ∀ a b : supportBlock P.denotation.table x, side a = side b →
      P.denotation.table a b = 0)
    (Fb : BipartiteNormalForm (fun (a : {a : supportBlock P.denotation.table x // side a = false})
      (b : {b : supportBlock P.denotation.table x // side b = true}) => P.denotation.table a b))
    (i j : Fin (Fintype.card (SubsetColour q (blockColours P x)))) :
    (blockPresentation P x).interaction.table i j = 0 ↔ blockSide P x side i =
      blockSide P x side j := by
  have hden : ∀ i j, (blockPresentation P x).interaction.table i j = 0 ↔
      P.denotation.table (blockEquiv P x i) (blockEquiv P x j) = 0 := fun i j => by
    change _ ↔ P.field.intoQbar _ = 0
    rw [map_eq_zero]
    rfl
  rw [hden]
  constructor
  · intro h
    by_contra hne
    unfold blockSide at hne
    cases hi : side (blockEquiv P x i) <;> cases hj : side (blockEquiv P x j)
    · exact hne (by rw [hi, hj])
    · exact Fb.entry_ne_zero ⟨blockEquiv P x i, hi⟩ ⟨blockEquiv P x j, hj⟩ h
    · exact Fb.entry_ne_zero ⟨blockEquiv P x j, hj⟩ ⟨blockEquiv P x i, hi⟩
        ((P.denotation.symmetric _ _).trans h)
    · exact hne (by rw [hi, hj])
  · exact zero _ _

/-- **A bipartite block meeting the criterion is in FP.** -/
theorem hasPolynomialTimeAlgorithm_block_of_finiteTypeBipartiteNormalForm (P : Presentation q)
    (x : Fin q) (side : supportBlock P.denotation.table x → Bool)
    (zero : ∀ a b : supportBlock P.denotation.table x, side a = side b →
      P.denotation.table a b = 0)
    (h : HasFiniteTypeBipartiteNormalForm
      (fun (a : {a : supportBlock P.denotation.table x // side a = false})
        (b : {b : supportBlock P.denotation.table x // side b = true}) => P.denotation.table a b)) :
    HasPolynomialTimeAlgorithm (blockPresentation P x) := by
  obtain ⟨Fb, n, n', hn, hn', ft⟩ := h
  have support := blockSide_support P x side zero Fb
  refine hasPolynomialTimeAlgorithm_block_of_bipartiteDouble P x (blockSide P x side) support ?_
  exact (BipartiteNormalForm.fp_and_hard (blockPresentation P x).field
    (sideBlock (blockPresentation P x) (blockSide P x side))
    (Fb.comap (blockRowEquiv P x side) (blockColEquiv P x side)) hn hn').1 ft

/-- **A bipartite block with a normal form whose Hadamard parts have infinite
type is `#P`-hard.** -/
theorem isTuringHard_block_of_bipartiteNormalForm (P : Presentation q) (x : Fin q)
    (side : supportBlock P.denotation.table x → Bool)
    (zero : ∀ a b : supportBlock P.denotation.table x, side a = side b →
      P.denotation.table a b = 0)
    (Fb : BipartiteNormalForm (fun (a : {a : supportBlock P.denotation.table x // side a = false})
      (b : {b : supportBlock P.denotation.table x // side b = true}) => P.denotation.table a b))
    (h : ¬ HasFiniteTypeBipartiteNormalForm
      (fun (a : {a : supportBlock P.denotation.table x // side a = false})
        (b : {b : supportBlock P.denotation.table x // side b = true}) => P.denotation.table a b)) :
    IsTuringHard (blockPresentation P x) := by
  have support := blockSide_support P x side zero Fb
  obtain ⟨n, hn⟩ := Fb.exists_rowAdmissible
  obtain ⟨n', hn'⟩ := Fb.exists_colAdmissible
  have nft : ¬ SymPlGH.Paper.FiniteTypeBlock (Fb.hadamardPart n n') := fun ft =>
    h ⟨Fb, n, n', hn, hn', ft⟩
  refine (isTuringHard_iff_bipartiteDouble _ (blockSide P x side) support).2 ?_
  exact (BipartiteNormalForm.fp_and_hard (blockPresentation P x).field
    (sideBlock (blockPresentation P x) (blockSide P x side))
    (Fb.comap (blockRowEquiv P x side) (blockColEquiv P x side)) hn hn').2 nft

/-- **The twinned Hadamard block of a bipartite block in normal form**: for
every bipartite normal form there is a twinned Hadamard block `B₀`, the zero
sheet of a passing run, of finite type exactly when any Hadamard part of the
form has, such that the problem of the bipartite double of the block is in FP if
that of `B₀` is and `#P`-hard if that of `B₀` is. -/
theorem BipartiteNormalForm.exists_twinnedHadamardBlock {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) :
    ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ ∧
      (∀ (L' R' : Type) [Fintype L'] [Fintype R'] (D : Matrix L' R' Qbar), Fb.IsHadamardPartOf D →
        (SymPlGH.Paper.FiniteTypeBlock D ↔ SymPlGH.Paper.HasFiniteTypeBlock F B₀)) ∧
      (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B₀) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B₀) →
        IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) := by
  obtain ⟨l₀, r₀, B₀, sheet, tr, hT⟩ := BipartiteNormalForm.exists_sheet F B Fb
  obtain ⟨n, hn⟩ := Fb.exists_rowAdmissible
  obtain ⟨n', hn'⟩ := Fb.exists_colAdmissible
  refine ⟨l₀, r₀, B₀, (SymPlGH.Paper.isTwinnedHadamardBlock_iff_isSheet F B₀).2 sheet,
    fun L' R' _ _ D hD => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Fb.finiteTypeBlock_iff_of_isHadamardPartOf hD (Fb.isHadamardPartOf_hadamardPart hn hn'),
      hT hn hn']
    exact (SymPlGH.Paper.finiteTypeBlock_iff_sortedFRT _).symm
  · exact (SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B).1
      (tr.1 ((SymPlGH.Paper.hasPolynomialTimeAlgorithm_member_sorted F B₀).2 h))
  · exact (SymPlGH.Paper.isTuringHard_member_sorted F B).1
      (tr.2 ((SymPlGH.Paper.isTuringHard_member_sorted F B₀).2 h))

/-- **Theorem B (3), bipartite blocks.** If the problem of the bipartite double
of a zero-free rectangular block on two nonempty sides is not `#P`-hard, the
block has a bipartite normal form, and there is a twinned Hadamard block `B₀`,
of finite type exactly when the Hadamard parts of that normal form are, such
that the problem of the bipartite double of the block is in FP if that of `B₀`
is and `#P`-hard if that of `B₀` is. -/
theorem blockForm_three_bipartite {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (notHard : ¬ IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) :
    ∃ Fb : BipartiteNormalForm (fun x y => F.intoQbar (B x y)),
      ∃ (l₀ r₀ : ℕ) (B₀ : Fin l₀ → Fin r₀ → F.K), SymPlGH.Paper.IsTwinnedHadamardBlock F B₀ ∧
      (∀ (L' R' : Type) [Fintype L'] [Fintype R'] (D : Matrix L' R' Qbar), Fb.IsHadamardPartOf D →
        (SymPlGH.Paper.FiniteTypeBlock D ↔ SymPlGH.Paper.HasFiniteTypeBlock F B₀)) ∧
      (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B₀) →
        HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) ∧
      (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B₀) →
        IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) := by
  have hF : HasBipartiteNormalForm fun x y => F.intoQbar (B x y) := by
    by_contra h
    exact notHard (bipartiteDouble_hard_of_not_hasBipartiteNormalForm F B hl hr zeroFree h)
  obtain ⟨Fb⟩ := hF
  exact ⟨Fb, BipartiteNormalForm.exists_twinnedHadamardBlock F B Fb⟩

end SymPlGH.Paper
