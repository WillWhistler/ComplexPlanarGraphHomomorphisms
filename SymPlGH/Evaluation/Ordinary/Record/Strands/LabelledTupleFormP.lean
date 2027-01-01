module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainFramesL
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TupleCompress

/-!
# The form of an atom read at its faces in frames on index tuples, entry by entry

See Lemma 17.27. The analogue of `lform_of_entries` for the strand matrices read at the faces of the plain roles
(`LFormP`): in graded frames whose matrix-unit coordinates are the indicators of index tuples (`tupleB`), the form
holds as soon as, on coordinate tuples fitting the paths, the strand matrix read at the faces at the label of the left
face takes at the strand coordinates of the tuples the entry of the block where the law takes the input path to the
output path, and the block vanishes where it does not (`lformP_of_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The form of an atom read at its faces in frames on index tuples from its entries**: with the matrix-unit
coordinates of the frames the indicators of index tuples, the form holds when the block of the family at the tag point
vanishes on fitting coordinate tuples where the law does not take the input path to the output path (`hlaw`), and
where it does the strand matrix read at the faces at the label of the left face takes the entry of the block at the
strand coordinates of the tuples (`hent`). -/
theorem lformP_of_entries (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        (kronAt Φ (someL σ') ((withReaders T.signature).output a.1) (p 0) (p (Fin.last _)) *
          Ψ a (tagPointAt ι e t (idx a)) (p 0) (p (Fin.last _)) *
          (kronAt Φ (someL σ') ((withReaders T.signature).input a.1) (p 0) (p (Fin.last _)))ᴴ) o i = 0)
    (hent : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        κ (atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t (p 0) a
            (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) =
          (kronAt Φ (someL σ') ((withReaders T.signature).output a.1) (p 0) (p (Fin.last _)) *
            Ψ a (tagPointAt ι e t (idx a)) (p 0) (p (Fin.last _)) *
            (kronAt Φ (someL σ') ((withReaders T.signature).input a.1) (p 0) (p (Fin.last _)))ᴴ) o i) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx
      Ψ := by
  classical
  intro t p q hpq
  ext o i
  rw [hB, compress_tupleB]
  unfold fibreBlkΨ
  by_cases hf : LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i
  · simp only [hf, and_self, ↓reduceIte, Matrix.map_apply]
    by_cases hl : fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q
    · rw [compiledMLP_of_law ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl]
      exact hent t p q hl o i hf.1 hf.2
    · rw [compiledMLP_of_not ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t a hl, Matrix.zero_apply,
        map_zero]
      exact (hlaw t p q hpq hl o i hf.1 hf.2).symm
  · have hf' : ¬ (LabelsFit Φ (someL σ') _ q o ∧ LabelsFit Φ (someL σ') _ p i) := hf
    simp only [hf', ↓reduceIte]

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
