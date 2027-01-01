module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomMaps

/-!
# The fibre families of the atoms from the coupons and the readers

See Lemmas 17.27 and 17.16. A reader read at a fixed tag is a family of
label blocks in the fibre, the component of its controlled tensor at the opened point of the tag.

On the word of a letter followed by the empty word a family of label blocks is conjugated by the unitor
(`listEndFib`). The components of a map with a code leg on the word followed by the empty word are its components on
the word so conjugated (`codeCompOf_listCodeMap_fib`), and a projector of the components that keeps a family keeps it
there (`codeCompOf_listCodeMap_keepFib`).

From a family of the coupon atoms and families of the readers on the one-letter words of their letters, the fibre
family of all the atoms (`atomFamOf`) has at a reader atom the family of its reader (`readerFam_atomFamOf`), which is
the component of the map with a code leg of the reader atom at the point of its tag when the components of the readers
on the one-letter words are these families (`codeCompOf_readerAtomMap_fib`). For the fibres of generated maps it is the
fibre of the generated maps of the atoms (`atomFamOf_map`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix CodeLegs Strand
open scoped Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {D : ℕ} {C : CodeFibre Φ D}

/-- **A block of a family on a word, on the word followed by the empty word**: the block conjugated by the unitor. -/
def listEndFib {Y : Word (Option ι)} (a c : J₀) (M : Matrix (Φ.Idx Y a c) (Φ.Idx Y a c) ℂ) :
    Matrix (Φ.Idx (.tensor Y .empty) a c) (Φ.Idx (.tensor Y .empty) a c) ℂ :=
  Φ.map ⟨_, mem_unitR_symm Y⟩ a c * M * Φ.map ⟨_, mem_unitR' Y⟩ a c

/-- The fibre of a generated endomorphism of a word followed by the empty word is its fibre on the word so
conjugated. -/
theorem map_listEnd_fib {Y : Word (Option ι)} (P : F.homSpan Y Y) (a c : J₀) :
    Φ.map (listEnd P) a c = listEndFib Φ a c (Φ.map P a c) :=
  map_listEnd P a c

variable {Φ}

/-- **The components of a map with a code leg on the word followed by the empty word** are its components on the
word conjugated by the unitor. -/
theorem codeCompOf_listCodeMap_fib {Y : Word (Option ι)} {R : Mat F.dim Y (.tensor codeLetter Y)}
    (hR : R ∈ F.homSpan Y (.tensor codeLetter Y)) (hR' : listCodeMap R ∈ F.homSpan _ _) (a c : J₀) (i : Fin D) :
    codeCompOf C ⟨listCodeMap R, hR'⟩ a c i = listEndFib Φ a c (codeCompOf C ⟨R, hR⟩ a c i) :=
  codeCompOf_comp (C := C) ⟨R, hR⟩ ⟨_, mem_unitR' Y⟩ ⟨_, mem_unitR_symm Y⟩ a c i

/-- **A projector of the components of a map with a code leg that keeps a block** keeps it on the word followed by
the empty word, on the side of the output and on the side of the input. -/
theorem codeCompOf_listCodeMap_keepFib {Y : Word (Option ι)} {R : Mat F.dim Y (.tensor codeLetter Y)}
    (hR : R ∈ F.homSpan Y (.tensor codeLetter Y)) (hR' : listCodeMap R ∈ F.homSpan _ _) (a c : J₀) (i : Fin D)
    (M : Matrix (Φ.Idx Y a c) (Φ.Idx Y a c) ℂ) :
    (codeCompOf C ⟨R, hR⟩ a c i * M = M →
      codeCompOf C ⟨listCodeMap R, hR'⟩ a c i * listEndFib Φ a c M = listEndFib Φ a c M) ∧
    (M * codeCompOf C ⟨R, hR⟩ a c i = M →
      listEndFib Φ a c M * codeCompOf C ⟨listCodeMap R, hR'⟩ a c i = listEndFib Φ a c M) := by
  have hu := map_unitR_mul_symm (Φ := Φ) (Y := Y) a c
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [codeCompOf_listCodeMap_fib hR hR' a c i]
    simp only [listEndFib, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Φ.map ⟨_, mem_unitR' Y⟩ a c), hu, Matrix.one_mul,
      ← Matrix.mul_assoc (codeCompOf C ⟨R, hR⟩ a c i), h]
  · rw [codeCompOf_listCodeMap_fib hR hR' a c i]
    simp only [listEndFib, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Φ.map ⟨_, mem_unitR' Y⟩ a c), hu, Matrix.one_mul, ← Matrix.mul_assoc M, h]

end CodeLegs

/-! ## The fibre family of the atoms -/

namespace Ribbon

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} {C : CodeFibre Φ Dp}
  (σ' : Fin T.letters → ι)
  (Ψc : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  (Q : ∀ x : Fin T.letters, TagRefs → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') [x]) b c) (Φ.Idx (ofList (someL σ') [x]) b c) ℂ)

/-- **The fibre family of the atoms**: at a coupon atom the given family, at a reader atom the family of its reader
on the one-letter word of its letter, carried to the words of the atom. -/
def atomFamOf (a : RefAtom (withReaders T.signature)) (b c : J₀) :
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ :=
  Fin.addCases (motive := fun i => TagRefs → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output i)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input i)) b c) ℂ)
    (fun c r => Ψc (Fin.castAdd T.letters c, r))
    (fun x r => listCast (X := fun u v => ∀ b c : J₀,
        Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ)
      (withReaders_input_reader T.signature x).symm (withReaders_output_reader T.signature x).symm (Q x r))
    a.1 a.2 b c

/-- The fibre family of a coupon atom is that of the coupon. -/
theorem atomFamOf_coupon (c : Fin T.signature.coupons) (r : TagRefs) :
    atomFamOf Φ σ' Ψc Q (Fin.castAdd T.letters c, r) = Ψc (Fin.castAdd T.letters c, r) := by
  funext b c'
  simp only [atomFamOf, Fin.addCases_left]

/-- The fibre family of a reader atom is the cast reader projection. -/
theorem atomFamOf_reader (x : Fin T.letters) (r : TagRefs) :
    atomFamOf Φ σ' Ψc Q (Fin.natAdd T.signature.coupons x, r) =
      listCast (X := fun u v => ∀ b c : J₀,
          Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ)
        (withReaders_input_reader T.signature x).symm (withReaders_output_reader T.signature x).symm (Q x r) := by
  funext b c'
  simp only [atomFamOf, Fin.addCases_right]

/-- A family carried from a one-letter word, read back on it, is the family there. -/
theorem castFam_listCastFam {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : u = [x]) (hv : v = [x])
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') [x]) b c) (Φ.Idx (ofList (someL σ') [x]) b c) ℂ) (b c : J₀) :
    castFam Φ (someL σ') hu hv (listCast (X := fun u v => ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ) hu.symm hv.symm M) b c =
        M b c := by
  subst hu hv
  rfl

/-- **The family of a reader atom on the one-letter word of its letter is the family of its reader.** -/
theorem readerFam_atomFamOf (x : Fin T.letters) (t : ℕ) (b c : J₀) :
    readerFam Φ (someL σ') (atomFamOf Φ σ' Ψc Q) x t b c = Q x (readerRefs t) b c := by
  show castFam Φ (someL σ') (withReaders_input_reader T.signature x) (withReaders_output_reader T.signature x)
    (atomFamOf Φ σ' Ψc Q (Fin.natAdd T.signature.coupons x, readerRefs t)) b c = _
  rw [atomFamOf_reader]
  exact castFam_listCastFam Φ σ' _ _ (Q x (readerRefs t)) b c

/-- The component at an opened point of a map carried from a one-letter word is the family carried from there, when
it is on the one-letter word. -/
theorem codeCompOf_listCast_fib {x : Fin T.letters} {u v : List (Fin T.letters)} (hu : [x] = u) (hv : [x] = v)
    (RW : Mat F.dim (ofList (someL σ') [x]) (.tensor codeLetter (ofList (someL σ') [x])))
    (hRW : RW ∈ F.homSpan _ _)
    (M : ∀ b c : J₀, Matrix (Φ.Idx (ofList (someL σ') [x]) b c) (Φ.Idx (ofList (someL σ') [x]) b c) ℂ) (b c : J₀)
    (i : Fin Dp) (h : codeCompOf C ⟨RW, hRW⟩ b c i = M b c)
    (N : Mat F.dim (ofList (someL σ') u) (.tensor codeLetter (ofList (someL σ') v))) (hN : N ∈ F.homSpan _ _)
    (hNe : N = listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (.tensor codeLetter (ofList (someL σ') v)))
      hu hv RW) :
    codeCompOf C ⟨N, hN⟩ b c i = listCast (X := fun u v => ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') v) b c) (Φ.Idx (ofList (someL σ') u) b c) ℂ) hu hv M b c := by
  subst hu hv hNe
  exact h

/-- **The components of the maps with a code leg of the reader atoms at the points of their tags are the fibre family
of the atoms**, when on the one-letter words the components of the readers are the families of the readers. -/
theorem codeCompOf_readerAtomMap_fib
    (rdW : ∀ x : Fin T.letters, Mat F.dim (ofList (someL σ') [x]) (.tensor codeLetter (ofList (someL σ') [x])))
    (hrdW : ∀ x, rdW x ∈ F.homSpan _ _) (hrd : ∀ a, readerAtomMap σ' rdW a ∈ F.homSpan _ _)
    (pt : TagRefs → Fin Dp) (h : ∀ x r b c, codeCompOf C ⟨rdW x, hrdW x⟩ b c (pt r) = Q x r b c)
    (x : Fin T.letters) (r : TagRefs) (b c : J₀) :
    codeCompOf C ⟨readerAtomMap σ' rdW (Fin.natAdd T.signature.coupons x, r),
        hrd (Fin.natAdd T.signature.coupons x, r)⟩ b c (pt r) =
      atomFamOf Φ σ' Ψc Q (Fin.natAdd T.signature.coupons x, r) b c := by
  rw [atomFamOf_reader]
  exact codeCompOf_listCast_fib Φ σ' _ _ (rdW x) (hrdW x) (Q x r) b c (pt r) (h x r b c) _ _
    (readerAtomMap_reader σ' rdW x r)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
