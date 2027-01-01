module

public import SymPlGH.Decision.Even.CertEnc
public import SymPlGH.Decision.Even.CertTests
public import SymPlGH.Decision.Even.CertCode

@[expose] public section

attribute [local simp] Function.swap

/-!
# The alphabet of an even certificate in its model

See Section 42. In a model of an even certificate (a category with a flat reading and the
word-lemma data of Lemma 43.2), the layout determines the piece alphabet of the interval
calculation (`alphaOf`): the kinds of physical legs with their colours, the old letters (the remainders)
with their assignments and their decompositions (the encodings of the letters), and the pieces with their
parent legs and slots decoded from the layout. The names are those of the word spaces (`wordNames`).
Every colour type is a `Fin n`, numbered by itself (`numOf`). The rows of the decompositions of the name
products and of the old letters are represented by the readings of the encoding blocks (`rep_dec`,
`rep_odec`), the transposed piece tensors by their slots (`tensorOf`, `rep_tensor`), and the replica
colours of the marks are numbered by `finFunctionFinEquiv` (`markEquiv`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even

/-- The kind of a parent code (`0` a root corner). -/
def decPar (lay : EvenLayout) (p : ℕ) : Option (Fin lay.kinds.length) :=
  if h : p ≠ 0 ∧ p - 1 < lay.kinds.length then some ⟨p - 1, h.2⟩ else none

/-- The slot of a slot code. -/
def decSlot (s : Shape) (lay : EvenLayout) (c : ℕ) : Option (Fin lay.kinds.length ⊕ s.Rem) :=
  if c % 2 = 0 then (if h : c / 2 < lay.kinds.length then some (.inl ⟨c / 2, h⟩) else none)
  else (if h : c / 2 < s.nrem then some (.inr ⟨c / 2, h⟩) else none)

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData) (h : EvenFlat M.r M.R M.D)
  (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d) (lay : EvenLayout)

/-- The names of the word spaces of the model. -/
abbrev namesOf : NameData (K := ℂ) (NameCol M.r M.R M.D) := wordNames M.r h Dt.P Dt.E hP hE

/-- **The piece alphabet of an even certificate** in its model. -/
def alphaOf : PieceAlphabet ℂ (NameCol M.r M.R M.D) where
  Kind := Fin lay.kinds.length
  P k := Fin (lay.kd k)
  Old := s.Rem
  OA o := NameCol M.r M.R M.D (some o)
  odec o := listDecomp M.r h (encodings Dt.P Dt.E (wordOf (some o))) (encodings_isometry hP hE _)
  Piece := Fin lay.pieces.length
  parent π := decPar lay (lay.pieces.get π).1
  sig π := (lay.pieces.get π).2.1.filterMap (decSlot s lay)

/-- The numberings of the colours: every colour type is a `Fin n`. -/
def numOf : AlphaNum (alphaOf M Dt h hP hE lay) where
  hn _ := Num.fin _
  pn _ := Num.fin _
  on _ := Num.fin _

/-- **The transposed piece tensors** read from their slots. -/
def tensorOf (π : (alphaOf M Dt h hP hE lay).Piece) :
    Matrix ((alphaOf M Dt h hP hE lay).PO ((alphaOf M Dt h hP hE lay).parent π))
      ((alphaOf M Dt h hP hE lay).SigCol ((alphaOf M Dt h hP hE lay).sig π)) ℂ :=
  (Rep.read ((numOf M Dt h hP hE lay).sig _) ((numOf M Dt h hP hE lay).po _)
    (s.mat A (pslot (lay.pieces.get π))))ᵀ

/-- The representing matrix of a piece is the tensor of the representations of its signature and
    position. -/
theorem rep_tensor (π : (alphaOf M Dt h hP hE lay).Piece)
    (hb : Boxed ((numOf M Dt h hP hE lay).sig ((alphaOf M Dt h hP hE lay).sig π)).n
      ((numOf M Dt h hP hE lay).po ((alphaOf M Dt h hP hE lay).parent π)).n
      (s.mat A (pslot (lay.pieces.get π)))) :
    Rep ((numOf M Dt h hP hE lay).sig _) ((numOf M Dt h hP hE lay).po _) (tensorOf M Dt h hP hE lay π)ᵀ
      (s.mat A (pslot (lay.pieces.get π))) := by
  rw [tensorOf, transpose_transpose]
  exact Rep.rep_read hb

/-- **The rows of the decompositions of the name products** are represented by the readings of the
encoding blocks. -/
theorem rep_dec (i j : Option s.Rem) (e : ((namesOf M Dt h hP hE).dec i j).β) :
    Rep ((numOf M Dt h hP hE lay).hn (((namesOf M Dt h hP hE).dec i j).name e))
      (((numOf M Dt h hP hE lay).hn i).prod ((numOf M Dt h hP hE lay).hn j))
      (((namesOf M Dt h hP hE).dec i j).row e)
      (M.r.read ((encodings Dt.P Dt.E (.tensor (wordOf i) (wordOf j))).get e).2.2) := by
  refine ⟨?_, fun x y => ?_⟩
  · refine (M.r.boxed _).mono ?_ ?_
    · show M.r.osz _ = M.r.osz _
      rw [osz_normal M.r h]
      rfl
    · show M.r.osz _ = M.r.osz _ * M.r.osz _
      rw [osz_tensor]
  · show (matOf M.r _) _ _ = M.r.read _ _ _
    simp only [matOf, fm, Num.idx_prod, numOf, Num.idx_fin, Num.fin, pairEquiv, Equiv.trans_apply,
      finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    congr 1

/-- **The rows of the decompositions of the old letters** are represented by the readings of the
encoding blocks. -/
theorem rep_odec (o : (alphaOf M Dt h hP hE lay).Old) (b : ((alphaOf M Dt h hP hE lay).odec o).β) :
    Rep ((numOf M Dt h hP hE lay).hn (((alphaOf M Dt h hP hE lay).odec o).name b))
      ((numOf M Dt h hP hE lay).on o) (((alphaOf M Dt h hP hE lay).odec o).row b)
      (M.r.read ((encodings Dt.P Dt.E (wordOf (some o))).get b).2.2) := by
  refine ⟨?_, fun x y => ?_⟩
  · refine (M.r.boxed _).mono ?_ rfl
    show M.r.osz _ = M.r.osz _
    rw [osz_normal M.r h]
    rfl
  · rfl

/-- **The numbering of the replica colours of a mark**: the four digits of the mixed replica, the first digit least
significant. -/
def markEquiv {q : ℕ} (mk : Fin lay.kinds.length) (hq : q ^ 4 = lay.kd mk) :
    (Fin 4 → Fin q) ≃ (alphaOf M Dt h hP hE lay).P mk :=
  finFunctionFinEquiv.trans (finCongr hq)

end SymPlGH.Decision.Even.Cert
