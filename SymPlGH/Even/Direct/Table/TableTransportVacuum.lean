module

public import SymPlGH.Even.Direct.TransportVacuumLaw
public import SymPlGH.Even.Direct.Table.TableStrandLaws
public import SymPlGH.Even.Direct.BankLetterCoordinates

/-!
# The letter transports of the replay table carry the vacua to the vacua

Lemma 14.13 (`β(x ⊗ ω_M) = ω_N ⊗ x`), Lemma 14.13. For every letter `y` of the replay table of an
even datum and every current `M` of the bank of the
shore `s`, transported to `N = shoreTr s y M`, the letter transport carries the conjugate row sums of the
coordinates of `M` to those of `N` (`shore_rowVacuum`), and the flagged vacuum of `M` to a unit multiple of that
of `N` (`shore_vacuum`): `Σ_a β(n, j; b, a) conj ω_M(a) = [j = b] c conj ω_N(n)`, `c` a unit of the table field.
The inputs are the orthonormal coordinates, the constant row sums and the vacua of the bank letters
(`bankCoordL_orthonormal`, `bankCoordL_row`, `bankVacuumL_row` and their mirrors), the range fact
(`EvenTableLetters.letterRange`), the magic of the strand passages, and the norm of the row sums, which is the same
for all currents of a bank (`rowNormL`: `Σ_a |r_a|² = |α|^(-2)`, `α` the length of the root atom chart).

* `strandRow`, `strandVacuum`, `rowNormL`, `rowNormR`, `shore_rowVacuum`, `shore_vacuum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
open scoped BigOperators Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The row sum of a coordinate of a letter of the bank of the shore `s` (at the first colour). -/
def strandRow (s : Bool) (x a : ℕ) : E.K.K :=
  ∑ v : Fin q, E.strandCoord s x a (Classical.arbitrary (Fin q)).val v.val

/-- The flagged vacuum of a current of the bank of the shore `s`. -/
def strandVacuum : (s : Bool) → TableBank DL DR s → List ℕ → E.K.K
  | false, M => E.vacStateL M
  | true, M => E.vacStateR M

/-- The strand coordinate of a bank letter at values is the embedding at the channel numbering. -/
theorem strandCoord_fin (s : Bool) (M : TableBank DL DR s) (a : ℕ) (u v : Fin q) :
    E.strandCoord s (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) a u.val v.val =
      E.embed (E.bankN s M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q s) (u, v))) := by
  rw [E.strandCoord_bankLetter, E.tableBankCoord_fin]

/-- **The coordinates of a bank letter are orthonormal** (Lemma 14.13). -/
theorem strandCoord_orthonormal (s : Bool) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (a a' : ℕ) (ha : a < E.dim x) (ha' : a' < E.dim x) :
    ∑ u : Fin q, ∑ v : Fin q, star (E.strandCoord s x a u.val v.val) * E.strandCoord s x a' u.val v.val =
      if a = a' then 1 else 0 := by
  obtain ⟨M, rfl⟩ := hx
  simp only [E.strandCoord_fin]
  cases s
  · exact E.bankCoordL_orthonormal M a a' ha ha'
  · exact E.bankCoordR_orthonormal M a a' ha ha'

/-- **The rows of the coordinates of a bank letter have constant sums** (Lemma 14.13). -/
theorem strandCoord_row (s : Bool) (x : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (a u : ℕ) (ha : a < E.dim x) (hu : u < q) :
    ∑ v : Fin q, E.strandCoord s x a u v.val = E.strandRow s x a := by
  obtain ⟨M, rfl⟩ := hx
  unfold strandRow
  rw [Finset.sum_congr rfl fun w _ => E.strandCoord_fin s M a ⟨u, hu⟩ w,
    Finset.sum_congr rfl fun w _ => E.strandCoord_fin s M a (Classical.arbitrary (Fin q)) w]
  cases s
  · exact E.bankCoordL_row M a ha ⟨u, hu⟩ _
  · exact E.bankCoordR_row M a ha ⟨u, hu⟩ _

/-- The comparison of the coordinates of a current with its chart is an isometry. -/
theorem bankBL_iso (M : TableBank DL DR false) : (E.bankBL M)ᴴ * E.bankBL M = 1 :=
  keyTransport_iso D DL DR C E.S E.J E.range (bankKey DL DR false M)

/-- The right bank block is an isometry. -/
theorem bankBR_iso (M : TableBank DL DR true) : (E.bankBR M)ᴴ * E.bankBR M = 1 :=
  keyTransport_iso D DL DR C E.S E.J E.range (bankKey DL DR true M)

/-- **The row sums of the coordinates of every current of `Bank_L` have one norm** (Lemma 14.13):
`Σ_a |r_a|² = |α|^(-2)`. -/
theorem rowNormL (M : TableBank DL DR false) (u : Fin q) :
    ∑ a : Fin (E.dim (E.bankN false M)),
        star (E.K.complexEmbedding (∑ v : Fin q, E.bankCoordL M a.val u v)) *
          E.K.complexEmbedding (∑ v : Fin q, E.bankCoordL M a.val u v) =
      star (L.codeAtomLength DL.root)⁻¹ * (L.codeAtomLength DL.root)⁻¹ := by
  simp only [E.bankCoordL_rowRead]
  have iso := congrFun (congrFun (E.bankBL_iso M) DL.root) DL.root
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at iso
  calc
    _ = star (L.codeAtomLength DL.root)⁻¹ * (L.codeAtomLength DL.root)⁻¹ *
          ∑ a : Fin (E.dim (E.bankN false M)),
            star (E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root) *
              E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [star_mul', star_star]; ring
    _ = _ := by
      have hs := Equiv.sum_comp (E.coordEquiv (bankKey DL DR false M))
        (fun x => star (E.bankBL M x DL.root) * E.bankBL M x DL.root)
      have one : ∑ a : Fin (E.dim (E.bankN false M)),
          star (E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root) *
            E.bankBL M (E.coordEquiv (bankKey DL DR false M) a) DL.root = 1 := hs.trans iso
      rw [one, mul_one]

/-- **The row sums of the coordinates of every current of `Bank_R` have one norm** (Lemma 14.13). -/
theorem rowNormR (M : TableBank DL DR true) (u : Fin q) :
    ∑ a : Fin (E.dim (E.bankN true M)),
        star (E.K.complexEmbedding (∑ v : Fin q, E.bankCoordR M a.val u v)) *
          E.K.complexEmbedding (∑ v : Fin q, E.bankCoordR M a.val u v) =
      star (T.codeAtomLength DR.root)⁻¹ * (T.codeAtomLength DR.root)⁻¹ := by
  simp only [E.bankCoordR_rowRead]
  have iso := congrFun (congrFun (E.bankBR_iso M) DR.root) DR.root
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at iso
  calc
    _ = star (T.codeAtomLength DR.root)⁻¹ * (T.codeAtomLength DR.root)⁻¹ *
          ∑ a : Fin (E.dim (E.bankN true M)),
            star (E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root) *
              E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [star_mul', star_star]; ring
    _ = _ := by
      have hs := Equiv.sum_comp (E.coordEquiv (bankKey DL DR true M))
        (fun x => star (E.bankBR M x DR.root) * E.bankBR M x DR.root)
      have one : ∑ a : Fin (E.dim (E.bankN true M)),
          star (E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root) *
            E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root = 1 := hs.trans iso
      rw [one, mul_one]

/-- The norm of the row sums of a bank letter depends only on the shore. -/
theorem strandRow_norm (s : Bool) (x x' : ℕ)
    (hx : x ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (hx' : x' ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s) :
    ∑ a : Fin (E.dim x), star (E.strandRow s x a.val) * E.strandRow s x a.val =
      ∑ a : Fin (E.dim x'), star (E.strandRow s x' a.val) * E.strandRow s x' a.val := by
  obtain ⟨M, rfl⟩ := hx
  obtain ⟨M', rfl⟩ := hx'
  apply E.K.complexEmbedding_injective
  simp only [map_sum, map_mul, E.star_emb]
  cases s
  · have eL : ∀ (N : TableBank DL DR false) (a : ℕ), E.strandRow false
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR false N) a =
          ∑ v : Fin q, E.bankCoordL N a (Classical.arbitrary (Fin q)) v := fun N a => by
      unfold strandRow
      simp only [E.strandCoord_bankLetter, E.tableBankCoord_fin]
      rfl
    simp only [eL]
    exact (E.rowNormL M _).trans (E.rowNormL M' _).symm
  · have eR : ∀ (N : TableBank DL DR true) (a : ℕ), E.strandRow true
        (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR true N) a =
          ∑ v : Fin q, E.bankCoordR N a (Classical.arbitrary (Fin q)) v := fun N a => by
      unfold strandRow
      simp only [E.strandCoord_bankLetter, E.tableBankCoord_fin]
      rfl
    simp only [eR]
    exact (E.rowNormR M _).trans (E.rowNormR M' _).symm

/-- **The letter transport carries the row sums of a current to those of the transported current** (for Lemma 14.13). -/
theorem shore_rowVacuum (s : Bool) (y : Letter) (hy : y.1 ∈ E.oldLetters) (M : ℕ)
    (hM : M ∈ strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) s)
    (n j b : ℕ) (hn : n < E.dim (E.shoreTr s y M)) (hj : j < E.dim y.1) (hb : b < E.dim y.1) :
    ∑ a : Fin (E.dim M), E.shoreBeta s y M n j b a.val * star (E.strandRow s M a.val) =
      (if j = b then 1 else 0) * star (E.strandRow s (E.shoreTr s y M) n) := by
  have hN := E.shoreTr_mem s y M hM
  exact TransportLabel.letterTransport_vacuum E.K.complexEmbedding E.K.complexEmbedding_injective E.star_emb
    (E.pass s y) (E.strandCoord s M) (E.strandCoord s (E.shoreTr s y M))
    (fun j i a b _ _ _ _ => (E.magic s).selfAdjoint y hy j i a b)
    (fun j k i a b hj hk hi ha hb => E.pass_colOrth s y hy j i k a b hj hi hk ha hb)
    (fun i a b hi ha hb => (E.magic s).column y hy i hi a b ha hb)
    (fun j a b hj ha hb => (E.magic s).row y hy j hj a b ha hb)
    (fun a a' ha ha' => E.strandCoord_orthonormal s M hM a a' ha ha')
    (fun a a' ha ha' => E.strandCoord_orthonormal s _ hN a a' ha ha')
    (E.strandRow s M) (E.strandRow s (E.shoreTr s y M))
    (fun a u ha hu => E.strandCoord_row s M hM a u ha hu)
    (fun a u ha hu => E.strandCoord_row s _ hN a u ha hu)
    (E.strandRow_norm s M _ hM hN) (E.shore_range s y hy M hM).1 n j b hn hj hb

/-- The flagged vacuum of a current is a unit times the row sums of its coordinates (for Lemma 14.13). -/
theorem strandVacuum_row (s : Bool) (M : TableBank DL DR s) :
    ∃ σ : E.K.Kˣ, ∀ a, a < E.dim (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) →
      E.strandVacuum s M [a] = σ * E.strandRow s (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M) a := by
  unfold strandRow
  have e := fun (a : ℕ) (w : Fin q) => E.strandCoord_fin s M a (Classical.arbitrary (Fin q)) w
  simp only [e]
  cases s
  · obtain ⟨σ, hσ⟩ := E.bankVacuumL_row M
    exact ⟨σ, fun a ha => hσ a ha _⟩
  · obtain ⟨σ, hσ⟩ := E.bankVacuumR_row M
    exact ⟨σ, fun a ha => hσ a ha _⟩

end EvenTableLetters

end SymPlGH.Record.Direct
