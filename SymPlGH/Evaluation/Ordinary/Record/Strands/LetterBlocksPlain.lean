module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainEntries
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledTupleFormP

/-!
# The forms of the plain role atoms from block data

See Lemma 17.27. The strand matrix of a
plain role read at its faces is, at the strand coordinates of two tuples of coordinates of the total fibres, the value
of its letters there: the reader entries of its input strands, the signs of its crossings and the entries of its
letters (`swapVal`). Its reading in frames on index tuples is the fibre block of the atom when that block
takes these values in the tuple coordinates (`lformP_of_units`).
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

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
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

omit [Fintype G] in
/-- **The form of an atom read at its faces from the values of its letters** (Lemma 17.19): when at the strand
coordinates of two tuples of coordinates of the total fibres the strand matrix of the atom read at its faces at a label
is a value `U` of the strand coordinates (`hU`), the form holds in frames on index tuples when the fibre block of the
atom at the tags vanishes off the law (`hlaw`) and, where the law holds, takes in the tuple coordinates the value `U`
at the label of the left face (`hblk`). -/
theorem lformP_of_units (a : RefAtom (withReaders T.signature)) {kt : ℕ}
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (hB : Fr.B = tupleB Φ (someL σ') (sOf ρ) tup)
    (legs : RefAtom (withReaders T.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
    (Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
      Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
    (U : (Fin kt → Fin d) → J₀ → List (Fin sd) → List (Fin sd) → Lp.K)
    (hU : ∀ (t : Fin kt → Fin d) (l : J₀) (o : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).output a.1))
      (i : WordIdx (pdim Φ (someL σ')) ((withReaders T.signature).input a.1)),
      atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l a
          (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o) (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
        U t l (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
          (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))
    (hlaw : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)), EndsAgree p q →
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p ≠ some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i → tagBlock (e := e) legs idx Ψ a t p o i = 0)
    (hblk : ∀ (t : Fin kt → Fin d) (p : Path J₀ ((withReaders T.signature).input a.1))
      (q : Path J₀ ((withReaders T.signature).output a.1)),
      fibreLawP lineR (tagSteps tagTr) ρ roleOf (List.ofFn t, List.ofFn t) a p = some q →
      ∀ o i, LabelsFit Φ (someL σ') _ q o → LabelsFit Φ (someL σ') _ p i →
        tagBlock (e := e) legs idx Ψ a t p o i =
          κ (U t (p 0) (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o))
            (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)))) :
    LFormP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) a (kt := kt) Fr legs idx Ψ :=
  lformP_of_entries ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a Fr tup hB legs idx Ψ hlaw
    fun t p q hl o i ho hi => by
      rw [hU]
      exact (hblk t p q hl o i ho hi).symm

/-- **The value of a line swap read at its faces at strand coordinates** (`swapProgram_atomMatAtP`). -/
def swapVal (ℓ ℓ' : LineLetter N) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (ys xs : List (Fin sd)) : Lp.K :=
        rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨0, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 0 0) *
          rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨1, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 l (xs.getD 1 0) *
          rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨0, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) (xs.getD 2 0) *
          rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨1, by norm_num⟩)
            (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ l) (xs.getD 3 0) *
          (bitSign (K := Lp.K) (par (xs.getD 1 0) * par (xs.getD 2 0)) *
           bitSign (K := Lp.K) (par (xs.getD 0 0) * par (xs.getD 2 0)) *
           bitSign (K := Lp.K) (par (xs.getD 1 0) * par (xs.getD 3 0)) *
           bitSign (K := Lp.K) (par (xs.getD 0 0) * par (xs.getD 3 0))) *
          (rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨2, by norm_num⟩)
              (refConfig (List.ofFn t, List.ofFn t) refs).1 l (ys.getD 0 0) *
            plainML (.swap ℓ ℓ') l (ys.getD 0 0) (xs.getD 2 0) *
            (if (ys.getD 1 0) = (xs.getD 3 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ')) ⟨3, by norm_num⟩)
              (refConfig (List.ofFn t, List.ofFn t) refs).1 l (ys.getD 1 0) else 0) *
            (if (ys.getD 2 0) = (xs.getD 0 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨2, by norm_num⟩)
              (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) (ys.getD 2 0) else 0) *
            (if (ys.getD 3 0) = (xs.getD 1 0) then rdDiag crd frRL (.reader (ρ.letter (.ofLine ℓ)) ⟨3, by norm_num⟩)
              (refConfig (List.ofFn t, List.ofFn t) refs).1 (lineR ℓ' l) (ys.getD 3 0) else 0))

/-- **The strand matrix of a line swap read at its faces is `swapVal`** at the strand coordinates of two tuples of
coordinates of the total fibres, with the reader letters of the lines diagonal. -/
theorem swapProgram_atomMatAtP_tup (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ ℓ' : LineLetter N) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀) (hRd : ∀ s v h l', PlainRd ρ s → (frRL s v h l').IsDiag)
    (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)
    (o' : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')))))
    (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ'))))) :
    atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.swap ℓ ℓ')), refs)
        (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o') (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i) =
      swapVal ρ lineR crd frRL plainML par ℓ ℓ' t refs l
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ o'))
        (toListS (sOf ρ) _ (tupCoords Φ (someL σ') crd (sOf ρ) Fr.gr tup _ i)) := by
  obtain ⟨h, h', j₀, j₁, j₂, j₃, hy⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (swap_output ρ ℓ ℓ') (sOf_ofLine ρ ℓ') (sOf_ofLine ρ ℓ) o'
  obtain ⟨k, k', i₀, i₁, i₂, i₃, hx⟩ := toListS_tupCoords_two_two Φ (someL σ') crd (sOf ρ) Fr.gr tup _ _
    (swap_input ρ ℓ ℓ') (sOf_ofLine ρ ℓ) (sOf_ofLine ρ ℓ') i
  rw [swapProgram_atomMatAtP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj ℓ ℓ' t refs l hRd _ _ _ _ _ _
    _ _ _ _ hy hx, hy, hx]
  rfl

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
