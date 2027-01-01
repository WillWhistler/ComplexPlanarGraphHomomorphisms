module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKron

/-!
# The code components of the readers, from the words of their letters

See Lemmas 17.16 and 17.27. The
component along an opened point of a map with a code leg on the left commutes with a map after its other leg
(`codeComp_one_kron`), so it is natural for the maps before and after (`codeCompOf_comp`). A reader given on the word
of its letter, whose components are the fibres of generated maps, therefore has on the one-letter word
(`listCodeMap`) the components that are the fibres of these maps on the one-letter word (`listEnd`,
`codeCompOf_listCodeMap`); at the reader atoms of a signature with readers (`readerAtomMap`) its components are the
fibres of every family of generated maps carried there from the one-letter words (`codeCompOf_readerAtomMap`), and so
are its blocks (`readerFam_listCast`).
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
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} {C : CodeFibre Φ D}

/-! ## Naturality of the components -/

/-- The component along an opened point of a joined opened point is the other factor at that point and zero at the
other points. -/
theorem codeComp_joined {X : Word (Option ι)} (a c : J₀) (i j : Fin D) (y : Φ.Idx X a c → ℂ) :
    codeComp C a c i (Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
      (I₂ := fun m => Φ.Idx X m c) a (C.pv a j) y) = (if i = j then (1 : ℂ) else 0) • y := by
  funext k
  simp only [codeComp, Matrix.mulVec_mulVec, (Φ.j_unitary codeLetter X a c).1, Matrix.one_mulVec, relTensorVec,
    dite_true, Pi.smul_apply, smul_eq_mul]
  rw [← C.pv_orthonormal a i j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- The component along an opened point of a sum is the sum of the components. -/
theorem codeComp_sum {X : Word (Option ι)} (a c : J₀) (i : Fin D) {κ : Type} (s : Finset κ)
    (v : κ → Φ.Idx (.tensor codeLetter X) a c → ℂ) :
    codeComp C a c i (∑ j ∈ s, v j) = ∑ j ∈ s, codeComp C a c i (v j) := by
  simp only [codeComp_eq_mulVec, Matrix.mulVec_sum]

/-- **The component along an opened point commutes with a map after the other leg.** -/
theorem codeComp_one_kron {Y Y' : Word (Option ι)} (g : F.homSpan Y Y') (a c : J₀) (i : Fin D)
    (w : Φ.Idx (.tensor codeLetter Y) a c → ℂ) :
    codeComp C a c i (Φ.map ⟨(1 : Mat F.dim codeLetter codeLetter) ⊗ₖ g.1, F.tensor_mem (F.one_mem _) g.2⟩ a c *ᵥ w) =
      Φ.map g a c *ᵥ codeComp C a c i w := by
  conv_lhs => rw [codeLeft_expand (C := C) a c w]
  simp only [Matrix.mulVec_sum, codeComp_sum, one_kron_mulVec g a a c, codeComp_joined, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The component along an opened point is natural** for a map before the map with the code leg and a map after
its other leg. -/
theorem codeCompOf_comp {X X' Y Y' : Word (Option ι)} (R : F.homSpan X (.tensor codeLetter Y)) (f : F.homSpan X' X)
    (g : F.homSpan Y Y') (a c : J₀) (i : Fin D) :
    codeCompOf C ⟨((1 : Mat F.dim codeLetter codeLetter) ⊗ₖ g.1) * (R.1 * f.1),
        F.comp_mem (F.comp_mem f.2 R.2) (F.tensor_mem (F.one_mem _) g.2)⟩ a c i =
      Φ.map g a c * codeCompOf C R a c i * Φ.map f a c := by
  refine Matrix.ext_iff_mulVec.mpr fun ξ => ?_
  rw [codeCompOf_mulVec, map_mul_mulVec (F.comp_mem f.2 R.2) (F.tensor_mem (F.one_mem _) g.2),
    map_mul_mulVec f.2 R.2, codeComp_one_kron, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, codeCompOf_mulVec]

/-! ## From the word of a letter to the one-letter word -/

/-- **A map with a code leg on a word, on the word followed by the empty word.** -/
def listCodeMap {Y : Word (Option ι)} (R : Mat F.dim Y (.tensor codeLetter Y)) :
    Mat F.dim (.tensor Y .empty) (.tensor codeLetter (.tensor Y .empty)) :=
  ((1 : Mat F.dim codeLetter codeLetter) ⊗ₖ
      (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm : Mat F.dim Y (.tensor Y .empty))) *
    (R * (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit) : Mat F.dim (.tensor Y .empty) Y))

/-- The list code map of a real map is real. -/
theorem rReal_listCodeMap {Y : Word (Option ι)} {R : Mat F.dim Y (.tensor codeLetter Y)} (hR : RReal R) :
    RReal (listCodeMap R) :=
  ((RReal.of_diagram (.unitR Y)).comp hR).comp
    ((RReal.one _).kron ((RReal.of_diagram (F := F) (.adjoint (.unitR Y))).congr (ofEquiv_adj _)))

/-- **A generated endomorphism of a word, on the word followed by the empty word.** -/
def listEnd {Y : Word (Option ι)} (P : F.homSpan Y Y) : F.homSpan (.tensor Y .empty) (.tensor Y .empty) :=
  ⟨(ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm : Mat F.dim Y (.tensor Y .empty)) *
      (P.1 * (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit) : Mat F.dim (.tensor Y .empty) Y)),
    F.comp_mem (F.comp_mem (mem_unitR' Y) P.2) (mem_unitR_symm Y)⟩

/-- A generated endomorphism of a word followed by the empty word is its tensor product with the identity of the empty
word. -/
theorem listEnd_val {Y : Word (Option ι)} (P : F.homSpan Y Y) :
    (listEnd P).1 = P.1 ⊗ₖ (1 : Mat F.dim .empty .empty) := by
  show (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit).symm : Mat F.dim Y (.tensor Y .empty)) *
      (P.1 * (ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit) : Mat F.dim (.tensor Y .empty) Y)) = _
  rw [mul_ofEquiv, ofEquiv_mul]
  ext ⟨i, u⟩ ⟨j, w⟩
  cases u
  cases w
  simp [kroneckerMap_apply]

/-- The fibre of a list endomorphism. -/
theorem map_listEnd {Y : Word (Option ι)} (P : F.homSpan Y Y) (a c : J₀) :
    Φ.map (listEnd P) a c =
      Φ.map ⟨_, mem_unitR_symm Y⟩ a c * Φ.map P a c * Φ.map ⟨_, mem_unitR' Y⟩ a c := by
  rw [listEnd, Φ.map_comp ⟨_, F.comp_mem (mem_unitR' Y) P.2⟩ ⟨_, mem_unitR_symm Y⟩ a c,
    Φ.map_comp ⟨_, mem_unitR' Y⟩ P a c, Matrix.mul_assoc]

/-- The unitor of a word followed by the empty word, after its inverse, is the identity. -/
theorem map_unitR_mul_symm {Y : Word (Option ι)} (a c : J₀) :
    Φ.map ⟨_, mem_unitR' Y⟩ a c * Φ.map ⟨_, mem_unitR_symm Y⟩ a c = 1 := by
  rw [← Φ.map_comp ⟨_, mem_unitR_symm Y⟩ ⟨_, mem_unitR' Y⟩ a c, ← Φ.map_one Y a c]
  exact map_congr' (ofEquiv_symm_mul_self' (Equiv.prodUnique (Index F.dim Y) Unit).symm) _ _ a c

end CodeLegs

/-! ## At the reader atoms -/

namespace Ribbon

section Cast

variable {n : ℕ}

/-- A family over pairs of lists, carried along equalities of the lists. -/
def listCast {X : List (Fin n) → List (Fin n) → Type} {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v')
    (M : X u v) : X u' v' := by
  subst hu hv
  exact M

end Cast

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  (σ' : Fin T.letters → ι)

/-- **The maps with a code leg of the reader atoms**, carried from maps on the one-letter words of their letters; zero
at the coupons. -/
def readerAtomMap
    (rdW : ∀ x : Fin T.letters, Mat F.dim (ofList (someL σ') [x]) (.tensor codeLetter (ofList (someL σ') [x])))
    (a : RefAtom (withReaders T.signature)) :
    Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output a.1))) :=
  Fin.addCases (motive := fun i => Mat F.dim (ofList (someL σ') ((withReaders T.signature).input i))
      (.tensor codeLetter (ofList (someL σ') ((withReaders T.signature).output i))))
    (fun _ => 0)
    (fun x => listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (.tensor codeLetter (ofList (someL σ') v)))
      (withReaders_input_reader T.signature x).symm (withReaders_output_reader T.signature x).symm (rdW x))
    a.1

/-- The map of a reader atom is its reader word map. -/
theorem readerAtomMap_reader
    (rdW : ∀ x : Fin T.letters, Mat F.dim (ofList (someL σ') [x]) (.tensor codeLetter (ofList (someL σ') [x])))
    (x : Fin T.letters) (r : TagRefs) :
    readerAtomMap σ' rdW (Fin.natAdd T.signature.coupons x, r) =
      listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (.tensor codeLetter (ofList (someL σ') v)))
        (withReaders_input_reader T.signature x).symm (withReaders_output_reader T.signature x).symm (rdW x) := by
  simp only [readerAtomMap, Fin.addCases_right]

/-- The maps with a code leg of the reader atoms are ray-realized when those of the letters are and zero is. -/
theorem rReal_readerAtomMap
    (rdW : ∀ x : Fin T.letters, Mat F.dim (ofList (someL σ') [x]) (.tensor codeLetter (ofList (someL σ') [x])))
    (hrdW : ∀ x, RReal (rdW x)) (hzero : ∀ X Y : Word (Option ι), RReal (0 : Mat F.dim X Y))
    (a : RefAtom (withReaders T.signature)) : RReal (readerAtomMap σ' rdW a) := by
  obtain ⟨i, r⟩ := a
  cases i using Fin.addCases with
  | left c =>
    simp only [readerAtomMap, Fin.addCases_left]
    exact hzero _ _
  | right x =>
    rw [readerAtomMap_reader]
    have key : ∀ (u v : List (Fin T.letters)) (hu : [x] = u) (hv : [x] = v),
        RReal (listCast (X := fun u v => Mat F.dim (ofList (someL σ') u) (.tensor codeLetter (ofList (someL σ') v)))
          hu hv (rdW x)) := by
      intro u v hu hv
      subst hu hv
      exact hrdW x
    exact key _ _ _ _

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
