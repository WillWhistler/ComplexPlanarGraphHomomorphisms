module

public import SymPlGH.Even.Support.TableBridge
public import SymPlGH.Even.Direct.BentCoupons
public import SymPlGH.Problem.Marked.MarkedUnbendTail
public import SymPlGH.Problem.Marked.MarkedStateRotateBlocks

/-!
# Maps between old words and states on the bent word

Section 14 (the genuine dual reverses the whole word) and
Section 42 (a map is bent to a state, and the bend of any allowed map is allowed). An actual placed map `G`
from the physical word of `V` to that of `W`, bent along its input to the left (`bendInput`, then the rotation of the
state `rotateStateBlocks`), is an actual placed state on the physical word of `WordNode.dualWord V ++ W`, whose
compression at `v.reverse ++ w` is the compression of `G` at `(w, v)` (`OldTable.exists_bentMap`). Conversely an
actual placed state on that word, rotated and unbent along the dual of `V` (`unbendTail`), is an actual placed map
with the same compressions (`OldTable.exists_unbentState`). No conjugation enters: the coordinates of the dual word
are the conjugate reversed coordinates of the word (`wordEmbed_dualWord`), and the compression conjugates them once
more.

A map `f : V → W` is native exactly when its bent vector `OldTable.bentVec`, the state on `WordNode.dualWord V ++ W`
whose entry at the assignment `(v^rev, w)` is the entry of `f` at `(w, v)`, is native
(`OldTable.mem_hom_iff_bentVec`). The native states on an old word are the complex combinations of the complex values
of the actual states of the table (`OldTable.mem_unitHom_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace OldTable

variable (E : EvenTableLetters D DL DR C)

/-- The current word of a numbered letter has the length of its physical word. -/
theorem current_length (n : ℕ) : (E.current n).length = (E.fine n).length := by
  have h1 := ofFn_letterObj_word E (n, false)
  have h2 := ofFn_letterObj_cur E (n, false)
  simp only [orFine, orCurrent, Bool.false_eq_true, ite_false] at h1 h2
  rw [← h1, ← h2, List.length_ofFn, List.length_ofFn]

/-- The current word of an old word has the length of its fine word. -/
theorem oldWordCurrent_length (V : Word) :
    (wordCurrent D.residuePalette E.current V).length = (wordFine E.fine V).length :=
  length_wordCurrent_of fun a _ => current_length E a.1

/-- The fine word of the empty word is empty. -/
theorem empty_length : (wordFine E.fine []).length = 0 := by
  simp [wordFine]

/-- The fine word of a bent word has the sum of the lengths. -/
theorem bent_length (V W : Word) :
    (wordFine E.fine (WordNode.dualWord V ++ W)).length = (wordFine E.fine V).length + (wordFine E.fine W).length := by
  rw [wordFine_append, wordFine_dualWord, List.length_append, List.length_reverse]

/-- The fine word of a bent word, as an appended function. -/
theorem bent_word (V W : Word) :
    Fin.append ((wordFine E.fine V).get ∘ Fin.rev) (wordFine E.fine W).get ∘ Fin.cast (bent_length E V W) =
      (wordFine E.fine (WordNode.dualWord V ++ W)).get := by
  apply List.ofFn_injective
  rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_comp_rev, List.ofFn_get, List.ofFn_get, List.ofFn_get,
    wordFine_append, wordFine_dualWord]

/-- The current of a bent word, as an appended function. -/
theorem bent_current (V W : Word) :
    Fin.append (fun i => -currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) i.rev)
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W)) ∘ Fin.cast (bent_length E V W) =
      currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W)) := by
  apply List.ofFn_injective
  have hD : (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W)).length =
      (wordFine E.fine (WordNode.dualWord V ++ W)).length := oldWordCurrent_length E _
  rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_currentAt_eq _ hD,
    show (fun i : Fin (wordFine E.fine V).length =>
        -currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) i.rev) =
      (Neg.neg ∘ fun i => currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) i) ∘ Fin.rev from rfl,
    ofFn_comp_rev, ← List.map_ofFn, ofFn_currentAt_eq _ (oldWordCurrent_length E V),
    ofFn_currentAt_eq _ (oldWordCurrent_length E W), wordCurrent_append, wordCurrent_dualWord]

/-- **The compression of a state on the bent word** in the coordinates of the two words. -/
theorem compress_bent (V W : Word)
    (S : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get
      (wordFine E.fine (WordNode.dualWord V ++ W)).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W))))
    (v w : List ℕ) (hv : Valid E.dim V v) :
    compress E.ι E.fine E.embed [] (WordNode.dualWord V ++ W) S.table (v.reverse ++ w) [] =
      ∑ y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q, ∑ z : Fin (wordFine E.fine W).length → Fin q ⊕ Fin q,
        wordEmbed E.fine E.embed V v (List.ofFn y) * star (wordEmbed E.fine E.embed W w (List.ofFn z)) *
          E.ι (S.table (Fin.append (y ∘ Fin.rev) z ∘ Fin.cast (bent_length E V W)) Fin.elim0) := by
  have unit : ∀ Y : Fin (wordFine E.fine (WordNode.dualWord V ++ W)).length → Fin q ⊕ Fin q,
      ∑ e : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q,
        star (wordEmbed E.fine E.embed (WordNode.dualWord V ++ W) (v.reverse ++ w) (List.ofFn Y)) *
          E.ι (S.table Y e) * wordEmbed E.fine E.embed [] [] (List.ofFn e) =
        star (wordEmbed E.fine E.embed (WordNode.dualWord V ++ W) (v.reverse ++ w) (List.ofFn Y)) *
          E.ι (S.table Y Fin.elim0) := by
    intro Y
    have : Unique (Fin (wordFine E.fine []).length → Fin q ⊕ Fin q) :=
      ⟨⟨Fin.elim0⟩, fun f => funext fun k => k.elim0⟩
    rw [Fintype.sum_unique]
    have e0 : (default : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q) = Fin.elim0 := funext fun k => k.elim0
    have e2 : ∀ e : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q,
        wordEmbed E.fine E.embed [] [] (List.ofFn e) = 1 := by
      intro e
      rw [List.eq_nil_of_length_eq_zero (show (List.ofFn e).length = 0 by simp [wordFine])]
      rfl
    rw [e2, mul_one, e0]
  have emb : ∀ (y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) (z : Fin (wordFine E.fine W).length → Fin q ⊕ Fin q),
      wordEmbed E.fine E.embed (WordNode.dualWord V ++ W) (v.reverse ++ w)
          (List.ofFn (Fin.append (y ∘ Fin.rev) z ∘ Fin.cast (bent_length E V W))) =
        star (wordEmbed E.fine E.embed V v (List.ofFn y)) * wordEmbed E.fine E.embed W w (List.ofFn z) := by
    intro y z
    have lv : v.reverse.length = (WordNode.dualWord V).length := by
      rw [List.length_reverse, valid_length hv]
      simp [WordNode.dualWord]
    rw [ofFn_comp_cast, List.ofFn_fin_append, ofFn_comp_rev,
      wordEmbed_append_length (WordNode.dualWord V) W v.reverse w _ _ lv (by rw [wordFine_dualWord]; simp),
      wordEmbed_dualWord V v _ (valid_length hv) (by simp), List.reverse_reverse]
  unfold compress
  rw [Finset.sum_congr rfl fun Y _ => unit Y]
  let e : (Fin (wordFine E.fine (WordNode.dualWord V ++ W)).length → Fin q ⊕ Fin q) ≃
      (Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) × (Fin (wordFine E.fine W).length → Fin q ⊕ Fin q) :=
    (Equiv.arrowCongr (finCongr (bent_length E V W)) (Equiv.refl _)).trans ((Fin.appendEquiv _ _).symm.trans
      (Equiv.prodCongr (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)) (Equiv.refl _)))
  have he : ∀ p, e.symm p = Fin.append (p.1 ∘ Fin.rev) p.2 ∘ Fin.cast (bent_length E V W) := by
    intro p
    funext k
    rfl
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [he, emb, star_mul', star_star]

/-- **A placed map bent to the left is a placed state on the bent word** (Sections 14 and 42): its compression at
`v.reverse ++ w` is the compression of the map at `(w, v)`. -/
theorem exists_bentMap (V W : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine V).get (wordFine E.fine W).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W))) :
    ∃ S : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get
        (wordFine E.fine (WordNode.dualWord V ++ W)).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W))),
      ∀ v w, Valid E.dim V v → Valid E.dim W w →
        compress E.ι E.fine E.embed [] (WordNode.dualWord V ++ W) S.table (v.reverse ++ w) [] =
          compress E.ι E.fine E.embed V W G.table w v := by
  have hin : (Fin.elim0 : Fin 0 → Bool) ∘ Fin.cast (empty_length E) =
      (wordFine E.fine []).get := funext fun k => (Fin.cast (empty_length E) k).elim0
  have hq : (0 : Fin 0 → D.residuePalette.PortCurrent) ∘ Fin.cast (empty_length E) =
      currentAt D.residuePalette (wordCurrent D.residuePalette E.current []) :=
    funext fun k => (Fin.cast (empty_length E) k).elim0
  have key : ∃ S : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get
      (wordFine E.fine (WordNode.dualWord V ++ W)).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W))),
      ∀ (y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) (z : Fin (wordFine E.fine W).length → Fin q ⊕ Fin q),
        S.table (Fin.append (y ∘ Fin.rev) z ∘ Fin.cast (bent_length E V W)) Fin.elim0 = G.table z y := by
    refine ⟨recastOperator ((G.bendInput.castWordsAndCurrents rfl rfl
      (Subsingleton.elim _ (0 : Fin 0 → D.residuePalette.PortCurrent)) rfl).rotateStateBlocks) (empty_length E)
        (bent_length E V W) hin (bent_word E V W) hq (bent_current E V W), fun y z => ?_⟩
    refine (recastOperator_table _ _ _ _ _ _ _ _ _).trans ?_
    have c1 : (Fin.append (y ∘ Fin.rev) z ∘ Fin.cast (bent_length E V W)) ∘ Fin.cast (bent_length E V W).symm =
        Fin.append (y ∘ Fin.rev) z := by
      funext k
      simp
    simp only [c1]
    refine (rotateStateBlocks_table _ _ _).trans ?_
    refine (congrFun (congrFun (table_castWordsAndCurrents _ _ _ _ _) _) _).trans ?_
    exact table_bendInput _ _ _
  obtain ⟨S, table⟩ := key
  refine ⟨S, fun v w hv hw => ?_⟩
  rw [compress_bent E V W S v w hv]
  unfold compress
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [table y z]
  ring

/-- **A placed state on the bent word is a placed map** (Sections 14 and 42): rotated and unbent
along the dual of `V`, an
actual state on `WordNode.dualWord V ++ W` is an actual map `V → W` whose compression at `(w, v)` is the compression
of the state at `v.reverse ++ w`. -/
theorem exists_unbentState (V W : Word)
    (S : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get
      (wordFine E.fine (WordNode.dualWord V ++ W)).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W)))) :
    ∃ G : MarkedRectangularOperator D.residuePalette (wordFine E.fine V).get (wordFine E.fine W).get
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W)),
      ∀ v w, Valid E.dim V v → Valid E.dim W w →
        compress E.ι E.fine E.embed V W G.table w v =
          compress E.ι E.fine E.embed [] (WordNode.dualWord V ++ W) S.table (v.reverse ++ w) [] := by
  have hw1 : (wordFine E.fine (WordNode.dualWord V ++ W)).get ∘ Fin.cast (bent_length E V W).symm =
      Fin.append ((wordFine E.fine V).get ∘ Fin.rev) (wordFine E.fine W).get := by
    rw [← bent_word E V W]
    funext k
    simp
  have hp1 : currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W)) ∘
      Fin.cast (bent_length E V W).symm =
      Fin.append (fun i => -currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) i.rev)
        (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W)) := by
    rw [← bent_current E V W]
    funext k
    simp
  have hin1 : (wordFine E.fine []).get ∘ Fin.cast (empty_length E).symm = (Fin.elim0 : Fin 0 → Bool) :=
    funext fun k => k.elim0
  have hq1 : currentAt D.residuePalette (wordCurrent D.residuePalette E.current []) ∘
      Fin.cast (empty_length E).symm = (0 : Fin 0 → D.residuePalette.PortCurrent) :=
    funext fun k => k.elim0
  have hin2 : Fin.append (Fin.elim0 : Fin 0 → Bool) (wordFine E.fine V).get ∘ Fin.cast (Nat.zero_add _).symm =
      (wordFine E.fine V).get := by
    rw [Fin.elim0_append]
    funext k
    simp
  have hp2 : Fin.append (0 : Fin 0 → D.residuePalette.PortCurrent)
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) :
        Fin (wordFine E.fine V).length → D.residuePalette.PortCurrent) ∘ Fin.cast (Nat.zero_add _).symm =
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V) :
        Fin (wordFine E.fine V).length → D.residuePalette.PortCurrent) := by
    rw [show (0 : Fin 0 → D.residuePalette.PortCurrent) = Fin.elim0 from funext fun k => k.elim0, Fin.elim0_append]
    funext k
    simp
  have key : ∃ G : MarkedRectangularOperator D.residuePalette (wordFine E.fine V).get (wordFine E.fine W).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W)),
      ∀ (y : Fin (wordFine E.fine V).length → Fin q ⊕ Fin q) (z : Fin (wordFine E.fine W).length → Fin q ⊕ Fin q),
        G.table z y = S.table (Fin.append (y ∘ Fin.rev) z ∘ Fin.cast (bent_length E V W)) Fin.elim0 := by
    refine ⟨recastOperator (((recastOperator S (empty_length E).symm (bent_length E V W).symm hin1
      hw1 hq1 hp1).rotateStateBlocks).unbendTail DR.control.mirror) (Nat.zero_add _).symm rfl hin2 rfl hp2 rfl,
      fun y z => ?_⟩
    refine (recastOperator_table _ _ _ _ _ _ _ _ _).trans ?_
    have c1 : y ∘ Fin.cast (Nat.zero_add (wordFine E.fine V).length).symm.symm =
        Fin.append (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q) y := by
      rw [Fin.elim0_append]
    simp only [c1]
    refine (table_unbendTail _ DR.control.mirror D.presentation.field.complexEmbedding DR.control.edge
      DR.control.left DR.control.right _ _ _).trans ?_
    refine (rotateStateBlocks_table _ _ _).trans ?_
    refine (recastOperator_table _ _ _ _ _ _ _ _ _).trans ?_
    have c4 : (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q) ∘ Fin.cast (empty_length E).symm.symm =
        (Fin.elim0 : Fin (wordFine E.fine []).length → Fin q ⊕ Fin q) :=
      funext fun k => (Fin.cast (empty_length E) k).elim0
    exact congrArg₂ S.table rfl c4
  obtain ⟨G, table⟩ := key
  refine ⟨G, fun v w hv hw => ?_⟩
  rw [compress_bent E V W S v w hv]
  unfold compress
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [table y z]
  ring

/-- **The bent vector of a map** `V → W`: the state on `WordNode.dualWord V ++ W` whose entry at the assignment
`(v^rev, w)` is the entry of the map at `(w, v)`. -/
def bentVec (V W : Word) (f : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ) :
    Matrix (WordAssign E.dim (WordNode.dualWord V ++ W)) (WordAssign E.dim []) ℂ :=
  Matrix.of fun t _ => f (assignAppend (WordNode.dualWord V) W t).2
    (WordAssign.dualEquiv V (assignAppend (WordNode.dualWord V) W t).1)

/-- The assignment of the empty word. -/
def nilAssign (dim : ℕ → ℕ) : WordAssign dim [] := ()

/-- The map of a state on the bent word. -/
def unbentMat (V W : Word) (s : Matrix (WordAssign E.dim (WordNode.dualWord V ++ W)) (WordAssign E.dim []) ℂ) :
    Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ :=
  Matrix.of fun w v => s ((assignAppend (WordNode.dualWord V) W).symm ((WordAssign.dualEquiv V).symm v, w))
    (nilAssign E.dim)

/-- Unbending a bent vector gives it back. -/
theorem unbentMat_bentVec (V W : Word) (f : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ) :
    unbentMat E V W (bentVec E V W f) = f := by
  ext w v
  simp [unbentMat, bentVec, Matrix.of_apply]

/-- Bending is zero at zero. -/
theorem bentVec_zero (V W : Word) : bentVec E V W 0 = 0 := by
  ext t u
  simp [bentVec]

/-- Bending is additive. -/
theorem bentVec_add (V W : Word) (f g : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ) :
    bentVec E V W (f + g) = bentVec E V W f + bentVec E V W g := by
  ext t u
  simp [bentVec]

/-- Bending is homogeneous. -/
theorem bentVec_smul (V W : Word) (z : ℂ) (f : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ) :
    bentVec E V W (z • f) = z • bentVec E V W f := by
  ext t u
  simp [bentVec]

/-- Unbending is zero at zero. -/
theorem unbentMat_zero (V W : Word) : unbentMat E V W 0 = 0 := by
  ext t u
  simp [unbentMat]

/-- Unbending is additive. -/
theorem unbentMat_add (V W : Word) (s s' : Matrix (WordAssign E.dim (WordNode.dualWord V ++ W)) (WordAssign E.dim []) ℂ) :
    unbentMat E V W (s + s') = unbentMat E V W s + unbentMat E V W s' := by
  ext t u
  simp [unbentMat]

/-- Unbending is homogeneous. -/
theorem unbentMat_smul (V W : Word) (z : ℂ)
    (s : Matrix (WordAssign E.dim (WordNode.dualWord V ++ W)) (WordAssign E.dim []) ℂ) :
    unbentMat E V W (z • s) = z • unbentMat E V W s := by
  ext t u
  simp [unbentMat]

/-- The bent vector of a compressed map is the compression of the bent state. -/
theorem bentVec_compressMat (V W : Word)
    (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine V).get (wordFine E.fine W).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current V))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current W)))
    (S : MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get
      (wordFine E.fine (WordNode.dualWord V ++ W)).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (WordNode.dualWord V ++ W))))
    (hS : ∀ v w, Valid E.dim V v → Valid E.dim W w →
      compress E.ι E.fine E.embed [] (WordNode.dualWord V ++ W) S.table (v.reverse ++ w) [] =
        compress E.ι E.fine E.embed V W G.table w v) :
    bentVec E V W (compressMat E V W G) = compressMat E [] (WordNode.dualWord V ++ W) S := by
  ext t u
  obtain ⟨⟨t₁, t₂⟩, rfl⟩ := (assignAppend (dim := E.dim) (WordNode.dualWord V) W).symm.surjective t
  obtain ⟨v', rfl⟩ := (WordAssign.dualEquiv (dim := E.dim) V).symm.surjective t₁
  change E.K.complexEmbedding (compress E.ι E.fine E.embed V W G.table
      (WordAssign.toList W (assignAppend (WordNode.dualWord V) W
        ((assignAppend (WordNode.dualWord V) W).symm ((WordAssign.dualEquiv V).symm v', t₂))).2)
      (WordAssign.toList V (WordAssign.dualEquiv V (assignAppend (WordNode.dualWord V) W
        ((assignAppend (WordNode.dualWord V) W).symm ((WordAssign.dualEquiv V).symm v', t₂))).1))) =
    E.K.complexEmbedding (compress E.ι E.fine E.embed [] (WordNode.dualWord V ++ W) S.table
      (WordAssign.toList (WordNode.dualWord V ++ W)
        ((assignAppend (WordNode.dualWord V) W).symm ((WordAssign.dualEquiv V).symm v', t₂)))
      (WordAssign.toList [] u))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, toList_assignAppend_symm, WordAssign.toList_dualEquiv_symm]
  exact (congrArg E.K.complexEmbedding (hS _ _ (WordAssign.valid_toList V v') (WordAssign.valid_toList W t₂))).symm

/-- **A map between old words is native exactly when its bent vector is native** (Section 42). -/
theorem mem_hom_iff_bentVec (V W : Word) (f : Matrix (WordAssign E.dim W) (WordAssign E.dim V) ℂ) :
    f ∈ (flatObj E V).Hom (flatObj E W) ↔
      bentVec E V W f ∈ (flatObj E []).Hom (flatObj E (WordNode.dualWord V ++ W)) := by
  constructor
  · intro hf
    have h := mem_span_compressMat E V W hf
    refine Submodule.span_induction
      (p := fun x _ => bentVec E V W x ∈ (flatObj E []).Hom (flatObj E (WordNode.dualWord V ++ W)))
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨G, rfl⟩
      obtain ⟨S, hS⟩ := exists_bentMap E V W G
      rw [bentVec_compressMat E V W G S hS]
      exact compressMat_mem E [] _ S
    · rw [bentVec_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [bentVec_add]
      exact Submodule.add_mem _ hx hy
    · intro z x _ hx
      rw [bentVec_smul]
      exact Submodule.smul_mem _ z hx
  · intro hf
    have h := mem_span_compressMat E [] (WordNode.dualWord V ++ W) hf
    have back : unbentMat E V W (bentVec E V W f) ∈ (flatObj E V).Hom (flatObj E W) := by
      refine Submodule.span_induction
        (p := fun x _ => unbentMat E V W x ∈ (flatObj E V).Hom (flatObj E W)) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨S, rfl⟩
        obtain ⟨G, hG⟩ := exists_unbentState E V W S
        have e : unbentMat E V W (compressMat E [] (WordNode.dualWord V ++ W) S) = compressMat E V W G := by
          rw [← bentVec_compressMat E V W G S fun v w hv hw => (hG v w hv hw).symm, unbentMat_bentVec]
        rw [e]
        exact compressMat_mem E V W G
      · rw [unbentMat_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [unbentMat_add]
        exact Submodule.add_mem _ hx hy
      · intro z x _ hx
        rw [unbentMat_smul]
        exact Submodule.smul_mem _ z hx
    rwa [unbentMat_bentVec] at back

/-- The complex values of an actual state of the table, on the assignments of its word. -/
def stateVec (U : Word) (e : List ℕ → E.K.K) : Matrix (WordAssign E.dim U) (WordAssign E.dim []) ℂ :=
  Matrix.of fun t _ => E.K.complexEmbedding (e (WordAssign.toList U t))

/-- **The native states on an old word are the complex combinations of its actual states** (Lemma 14.20). -/
theorem mem_unitHom_iff (U : Word) (s : Matrix (WordAssign E.dim U) (WordAssign E.dim []) ℂ) :
    s ∈ (flatObj E []).Hom (flatObj E U) ↔
      s ∈ Submodule.span ℂ {s' | ∃ e, E.ActualState U e ∧ s' = stateVec E U e} := by
  constructor
  · intro hs
    have h := mem_span_compressMat E [] U hs
    refine Submodule.span_mono ?_ h
    rintro _ ⟨S, rfl⟩
    refine ⟨fun o => compress E.ι E.fine E.embed [] U S.table o [], ⟨S, 1, one_ne_zero, fun o _ => by simp⟩, ?_⟩
    ext t u
    rfl
  · intro hs
    refine Submodule.span_induction (p := fun x _ => x ∈ (flatObj E []).Hom (flatObj E U)) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨e, ⟨S, σ, -, he⟩, rfl⟩
      have eq : stateVec E U e = E.K.complexEmbedding σ • compressMat E [] U S := by
        ext t u
        simp only [stateVec, compressMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [he _ (WordAssign.valid_toList U t), map_mul]
        rfl
      rw [eq]
      exact Submodule.smul_mem _ _ (compressMat_mem E [] U S)
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro z x _ hx
      exact Submodule.smul_mem _ z hx

end OldTable

end SymPlGH.Even.Support
