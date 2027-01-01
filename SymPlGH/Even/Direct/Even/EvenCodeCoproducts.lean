module

public import SymPlGH.Even.Direct.Even.EvenRouteCodeInputs
public import SymPlGH.Core.CopyExchangeProjection

@[expose] public section

attribute [local simp] Function.swap

/-!
# The coproduct and the counit of the placed codes

Lemma 14.24 (the codes with their COPY, units and crossings), Section 13.

At the placement of a code on the local palette with extended coefficients (`ExchangeFamily.localPlacement`), the
coproduct `Δ` of the code is a bank member (`ExchangeFamily.localComul_mem`, from its placed COPY), and so is its counit
`ηᴴ` when its unit is placed on the residue palette (`ExchangeFamily.localCounit_mem`, the adjoint of the unit through
the mirror of the palette). These are the fields `comul` and `counit` of the physical frame of the even datum.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Even.Record
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace PortPlacement

variable {I : Type} [Fintype I] [DecidableEq I] (L : PortPlacement R I)

/-- A member whose input is a placement is a member at its word. -/
theorem mem_word_in {b : ℕ} {Y : Type} [Fintype Y] {v : Fin b → Bool} {p : Fin b → R.PortCurrent}
    {B : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ} {T : Matrix Y I ℂ}
    (h : T ∈ R.currentCodeMapBank L.shore v L.current p L.chart B) :
    T ∈ R.currentCodeMapBank (shores L.word) v (currents L.word) p L.wordChart B := by
  have k := R.currentCodeMapBank_recastCuts (A' := L.wordChart) (B' := B) h L.len_word rfl
    L.shores_word.symm rfl L.currents_word.symm rfl (Equiv.refl _) (Equiv.refl _) (by ext; rfl) rfl
  simpa using k

/-- A member whose output is the pair of two placements is a member at their words. -/
theorem mem_pair_out {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) {a : ℕ} {X : Type}
    [Fintype X] {u : Fin a → Bool} {p : Fin a → R.PortCurrent} {A : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ}
    {T : Matrix (I × J) X ℂ}
    (h : T ∈ R.currentCodeMapBank u (Fin.append L.shore M.shore) p (Fin.append L.current M.current) A
      (orderedProductChart L.chart M.chart)) :
    T ∈ R.currentCodeMapBank u (Fin.append (shores L.word) (shores M.word)) p
      (Fin.append (currents L.word) (currents M.word)) A (orderedProductChart L.wordChart M.wordChart) := by
  have hLM : len L.word + len M.word = L.n + M.n := by rw [L.len_word, M.len_word]
  have k := R.currentCodeMapBank_recastCuts (u' := u) (v' := Fin.append (shores L.word) (shores M.word))
    (p' := p) (q' := Fin.append (currents L.word) (currents M.word)) h rfl hLM rfl
    (by rw [L.shores_word, M.shores_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM]) rfl
    (by rw [L.currents_word, M.currents_word, append_comp_cast₂ L.len_word M.len_word _ _ hLM])
    (Equiv.refl _) (Equiv.refl _) (A' := A) (B' := orderedProductChart L.wordChart M.wordChart)
    rfl
    (by
      ext z ⟨x, y⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := (Fin.appendEquiv (len L.word) (len M.word)).surjective z
      change orderedProductChart L.chart M.chart (Fin.append u w ∘ Fin.cast hLM.symm) (x, y) =
        orderedProductChart L.wordChart M.wordChart (Fin.append u w) (x, y)
      rw [← append_comp_cast₂ L.len_word.symm M.len_word.symm u w hLM.symm,
        orderedProductChart_apply_append, orderedProductChart_apply_append]
      rfl)
  simpa using k

end PortPlacement

/-- The copy matrix of the code is the coordinate copy. -/
theorem codeCopyMatrix_eq_coordinateCopy (X : Type) [DecidableEq X] :
    SymPlGH.Evaluation.Frames.copyMatrix X = coordinateCopy (C := X) := by
  ext ⟨k, l⟩ i
  simp only [SymPlGH.Evaluation.Frames.copyMatrix, coordinateCopy, Prod.mk.injEq]

namespace ExchangeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : ExchangeFamily R σ)
  {E : ExactFieldPresentation} (period : ℕ) (lift : P.field.K →+* E.K)
  (keep : ∀ z, E.complexEmbedding (lift z) = P.field.complexEmbedding z)

include keep in
/-- **The coproduct of every code is a bank member** at its placement (Lemma 14.24): its placed COPY. -/
theorem localComul_mem (s : σ) :
    SymPlGH.Evaluation.Frames.copyMatrix (F.X s) ∈ (localExt R period lift).currentCodeMapBank
      (shores (localPlacement F period lift keep s).word)
      (Fin.append (shores (localPlacement F period lift keep s).word) (shores (localPlacement F period lift keep s).word))
      (currents (localPlacement F period lift keep s).word)
      (Fin.append (currents (localPlacement F period lift keep s).word)
        (currents (localPlacement F period lift keep s).word))
      (localPlacement F period lift keep s).wordChart
      (orderedProductChart (localPlacement F period lift keep s).wordChart
        (localPlacement F period lift keep s).wordChart) := by
  have c := F.copy s
  rw [append_zero_currents] at c
  rw [codeCopyMatrix_eq_coordinateCopy]
  refine PortPlacement.mem_word_in _ (PortPlacement.mem_pair_out _ _ ?_)
  change _ ∈ (localExt R period lift).currentCodeMapBank (F.word s) (Fin.append (F.word s) (F.word s))
    0 (Fin.append 0 0) (F.chart s) (orderedProductChart (F.chart s) (F.chart s))
  rw [append_zero_currents]
  exact currentCodeMapBank_toLocal period lift keep c

include keep in
/-- **The counit of every code is a bank member** at its placement (Lemma 14.24), when its unit is placed on the residue
palette: the adjoint of the unit through the mirror of the palette. -/
theorem localCounit_mem (M : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (M.period - 1)) =
      star (P.field.complexEmbedding (P.block i j)))
    (left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (M.leftLabel m) i) =
      star (P.field.complexEmbedding (P.leftFields.get m i)))
    (right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (M.rightLabel m) j) =
      star (P.field.complexEmbedding (P.rightFields.get m j)))
    (conj : P.field.K →+* P.field.K) (compatible : ∀ z, P.field.complexEmbedding (conj z) =
      star (P.field.complexEmbedding z)) (s : σ)
    (unit : unitColumn (F.X s) ∈ R.currentCodeMapBank (fun i : Fin 0 => i.elim0) (F.word s) 0 0
      (emptyChart q) (F.chart s)) :
    (unitColumn (F.X s))ᴴ ∈ (localExt R period lift).currentCodeMapBank
      (shores (localPlacement F period lift keep s).word)
      (shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (currents (localPlacement F period lift keep s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))))
      (localPlacement F period lift keep s).wordChart (emptyChart q) := by
  have adj := R.currentCodeMapBank_adjoint M edge left right conj compatible unit
  have e1 : shores (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))) = fun i : Fin 0 => i.elim0 :=
    funext fun i => i.elim0
  have e2 : currents (.empty : Decision.Spaces.Word (Typed.Letter (localExt R period lift))) = 0 :=
    funext fun i => i.elim0
  rw [e1, e2]
  exact PortPlacement.mem_word_in _ (currentCodeMapBank_toLocal period lift keep adj)

end ExchangeFamily

end SymPlGH.Record.Direct
