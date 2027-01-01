module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLeafStates
public import SymPlGH.Evaluation.Odd.Record.RealizedActual
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The native states of a chain read on the record (Section 44)

Section 44 (every vector of the row spaces is in the span of native diagrams at the given
boundary, since `A` there is ambient and each column is a restricted actual map up to scale evaluated at the
unit of its line; a bimodule map `u : L_g → F(T)` is determined by `r = u(η)`), Section 15 (an opened
map is actual when it is the compression of a member natural for the passages).

For a chain of the shores on the words with the projection letters, read on a placement of the record matched with
the frame bank of the actual class:

* `recStates`: **the native states of a word of the chain**: the span of the vectors whose coordinates in the record
  are states realized by members at the reference beside the record word; the reference of the record carries the
  line of a column, so these states are in general twisted by the slot automorphisms and not central;
* `recV_eq_recVec`: the value at the unit of an expression in the coordinates of the record is the vector of its
  column; `col_mem_recStates`: **the column of every expression of the table is a native state** when the record
  matrices of the leaves and the twisted cups of the letters are realized (`stateMem_recV`);
* `recVec_map_actual`: **the realization of an actual map of the words of the chain acts on the coordinates of the
  record by a realized map** (the actual map is the compression of a member of the bank through the isometries of the
  words into their base words, `PlacementMatch.realized_of_actual`); `recStates_map`: **the realizations of the actual
  maps carry the native states along**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

open scoped Notation.GE

/-- **The native states of a word of the chain** (Section 44): the span of the vectors whose coordinates in the record
are states realized by members at the reference beside the record word. -/
def recStates (w : List Bool) : Submodule ℂ (((GE).obj ((Dc.ext rl h₀).wordObj w)).bim.ι → ℂ) :=
  Submodule.span ℂ {v | S.StateMem sort R (.prod .ref (.word (recWord recLetter w))) (recVec m recLetter hletter w v)}

section Palette

variable (Tl : Pair.TwistLines (Dc.ext rl h₀) (GE)) {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶ (GE).obj ((Dc.ext rl h₀).wordObj (lw i))}

/-- **The value at the unit of an expression in the coordinates of the record is the vector of its column.** -/
theorem recV_eq_recVec {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    recV m Tl recLetter hletter e =
      recVec m recLetter hletter e.wd (BimCat.mat e.ev *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) := by
  ext p c
  exact congrArg (fun t => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e.wd))).W *ᵥ t)
    (p.1, lettersEquiv m.letter m.coord (recWord recLetter e.wd) p.2))
    (mulVec_mul_mul (BimCat.mat (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd))).hom)
      (BimCat.mat (Qw m recLetter hletter (h₀ := h₀) e.wd)) (BimCat.mat e.ev)
      (BimCat.unitVec (Fine.cornerRefFrobenius hV)))

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
    ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
      (Prod.map id (lettersEquiv m.letter m.coord u))))

include mul cross unitC passMem in
/-- **The column of every expression of the table is a native state** (Section 44: each column is a restricted actual
map up to scale evaluated at the unit of its line): its value at the unit is a realized state of the record
when the record matrices of the leaves and the twisted cups of the letters are realized (`stateMem_recV`). -/
theorem col_mem_recStates (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i)))
    (hcup : ∀ (b : Bool) (g : Tl.Gl), S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b])))
      (.prod .ref (.word (recWord recLetter [!b])))) (twistedCupRec m Tl recLetter hletter b g))
    {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    BimCat.mat e.ev *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV) ∈ recStates m recLetter hletter e.wd := by
  refine Submodule.subset_span ?_
  change S.StateMem sort R (.prod .ref (.word (recWord recLetter e.wd)))
    (recVec m recLetter hletter e.wd (BimCat.mat e.ev *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)))
  rw [← recV_eq_recVec m recLetter hletter Tl e]
  exact stateMem_recV m Tl recLetter hletter mul cross unitC passMem h_vv adj hleaf hcup e

end Palette

section Actual

/-- An identification of equal words of letters is actual. -/
theorem eqToHom_mem_frameAct {u v : ReadWords.Words (Fine.letterRead R hV hp P pass)} (h : u = v) :
    eqToHom h ∈ (Fine.frameAct R hV hp P pass B).actual := by
  subst h
  exact (Fine.frameAct R hV hp P pass B).id_mem _

/-- The map of an identification of equal words of letters is the identification of their readings. -/
theorem eqToHom_hom_words {u v : ReadWords.Words (Fine.letterRead R hV hp P pass)} (h : u = v) :
    (eqToHom h).hom = eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass)) h) := by
  subst h
  rfl

/-- **A map of the regular coordinates of the record read on the words of letters, applied to a vector of the
opening**, at the coordinates of the record. -/
theorem reindex_mulVec_apply (u v : List (Fin D.letters))
    (N : Matrix (D.Reg × WordIdx D.letterDim v) (D.Reg × WordIdx D.letterDim u) ℂ)
    (y : Fin D.rdim × (Fine.wordData R hV hp P pass (m.word u)).Y → ℂ) (p : D.Reg × WordIdx D.letterDim v) :
    (m.reindex u v N *ᵥ y) (p.1, lettersEquiv m.letter m.coord v p.2) =
      ∑ q, N p q * y (q.1, lettersEquiv m.letter m.coord u q.2) := by
  simp only [Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord u)).symm _ _ fun x => ?_
  simp only [PlacementMatch.reindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.symm_apply_apply,
    Prod.mk.eta, Prod.map_fst, Prod.map_snd, Equiv.apply_symm_apply]
  rfl

/-- **The realization of an actual map of the words of the chain acts on the coordinates of the record by a realized
map** (Lemma 15.16): an actual map of the words with the projection letters is the compression of an actual map of the
base words through the isometries of the words into their base words, and an actual map between opened words of letters
is realized (`PlacementMatch.realized_of_actual`). -/
theorem recVec_map_actual {T T' : List Bool} (f : (Dc.ext rl h₀).wordObj T ⟶ (Dc.ext rl h₀).wordObj T')
    (hf : f ∈ (ReadWords.extAct Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj)).actual) :
    ∃ M : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter T'))
        (D.Reg × WordIdx D.letterDim (recWord recLetter T)) ℂ,
      S.Realized sort R (.prod .ref (.word (recWord recLetter T))) (.prod .ref (.word (recWord recLetter T'))) M ∧
      ∀ v, recVec m recLetter hletter T' (BimCat.mat ((GE).map f) *ᵥ v) = M * recVec m recLetter hletter T v := by
  obtain ⟨g, hg, hfg⟩ := hf
  have eT := baseWord_ext m rl h₀ recLetter hletter T
  have eT' := baseWord_ext m rl h₀ recLetter hletter T'
  -- the actual map between the opened words of letters
  let g' : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (m.word (recWord recLetter T))
      (m.word (recWord recLetter T')) :=
    eqToHom (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) eT.symm ≫ g ≫
      InducedCategory.homMk (BimCat.bimMonoidalDagger.adjoint
        (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).wordObj T')) ≫
          ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).wordObj T')) ≫
      eqToHom (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) eT'
  have hg' : g' ∈ (Fine.frameAct R hV hp P pass B).actual :=
    (Fine.frameAct R hV hp P pass B).comp_mem (eqToHom_mem_frameAct eT.symm)
      ((Fine.frameAct R hV hp P pass B).comp_mem hg
        ((Fine.frameAct R hV hp P pass B).comp_mem
          (ReadWords.liftJ_proj (Fine.frameAct R hV hp P pass B)
            (ReadWords.jSum_proj (fun a => (rl a).proj) ReadWords.projJ_proj) ((Dc.ext rl h₀).wordObj T'))
          (eqToHom_mem_frameAct eT')))
  obtain ⟨M, hb, hM, htr⟩ := m.realized_of_actual R hV hp pass hg'
  refine ⟨M, hM, fun v => ?_⟩
  -- the actual map read on the base words
  have key : f.hom ≫ Qw m recLetter hletter (h₀ := h₀) T' = Qw m recLetter hletter (h₀ := h₀) T ≫ g'.hom := by
    rw [hfg]
    simp only [Qw, g', InducedCategory.comp_hom, InducedCategory.homMk_hom, eqToHom_hom_words, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- the vector read on the opening of the record word of the target
  have e : f.hom ≫ Qw m recLetter hletter (h₀ := h₀) T' ≫
      (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T'))).hom =
        (Qw m recLetter hletter (h₀ := h₀) T ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter T))).hom) ≫
          Fine.wordTransport R hV hp P pass g'.hom := by
    rw [← Category.assoc, key]
    simp only [Fine.wordTransport, Category.assoc, Iso.hom_inv_id_assoc]
  have hopen : openedChainVec m recLetter hletter T' (BimCat.mat ((GE).map f) *ᵥ v) =
      BimCat.mat (Fine.wordTransport R hV hp P pass g'.hom) *ᵥ openedChainVec m recLetter hletter T v :=
    (Matrix.mulVec_mulVec v _ _).trans ((congrArg (· *ᵥ v) (congrArg BimCat.mat e)).trans
      (Matrix.mulVec_mulVec v _ _).symm)
  have hW : (Fine.wordData R hV hp P pass (m.word (recWord recLetter T'))).W *ᵥ
      openedChainVec m recLetter hletter T' (BimCat.mat ((GE).map f) *ᵥ v) =
        m.reindex (recWord recLetter T) (recWord recLetter T') M *ᵥ
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter T))).W *ᵥ
            openedChainVec m recLetter hletter T v) := by
    rw [hopen, htr]
    have step := (Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * (Fine.wordData R hV hp P pass
      (m.word (recWord recLetter T))).W) (Matrix.mul_assoc _ _ _).symm).trans hb.proj.symm)
    exact (Matrix.mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ openedChainVec m recLetter hletter T v) step).trans
      (Matrix.mulVec_mulVec _ _ _).symm)
  ext p c
  exact (congrFun hW (p.1, lettersEquiv m.letter m.coord (recWord recLetter T') p.2)).trans
    (reindex_mulVec_apply m (recWord recLetter T) (recWord recLetter T') M _ p)

/-- **The realizations of the actual maps of the words of the chain carry the native states along** (Section 44: the
ambient arrows are the spans of the native diagrams): an actual map acts on the coordinates of the record by a realized
map, which takes realized states to realized states. -/
theorem recStates_map {T T' : List Bool} (f : (Dc.ext rl h₀).wordObj T ⟶ (Dc.ext rl h₀).wordObj T')
    (hf : f ∈ (ReadWords.extAct Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
      (fun a => (rl a).proj)).actual)
    (v : ((GE).obj ((Dc.ext rl h₀).wordObj T)).bim.ι → ℂ) (hv : v ∈ recStates m recLetter hletter T) :
    BimCat.mat ((GE).map f) *ᵥ v ∈ recStates m recLetter hletter T' := by
  obtain ⟨M, hM, hMv⟩ := recVec_map_actual m recLetter hletter f hf
  induction hv using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ?_
    change S.StateMem sort R (.prod .ref (.word (recWord recLetter T')))
      (recVec m recLetter hletter T' (BimCat.mat ((GE).map f) *ᵥ x))
    rw [hMv]
    exact SlotPlacementData.StateMem.of_realized hM hx
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c hx

end Actual

end SymPlGH.Evaluation.Odd.Record
