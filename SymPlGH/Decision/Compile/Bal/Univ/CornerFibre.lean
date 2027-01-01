module

public import SymPlGH.Decision.Compile.Bal.Univ.CornerRead
public import SymPlGH.Tensor.Symmetry.OrdinarySize
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Decision.Spaces.Sharp.Data
public import SymPlGH.Decision.Spaces.Pair.CornerCriterion

/-!
# The ordinary fibre of a simple-unit corner

Lemma 43.1, ordinary fibres and their sizes: each summand is rigid with simple
unit. Theorem 13.32 applies to it. The exchanged cups give ordinary coordinates with standard cups, with
dimension from `0` to `p` by the permutation Gram bound of Theorem 13.32.

Let `K` be a `ℂ`-linear monoidal dagger category with faithful positive functionals and
finite-dimensional Hom spaces, central letters `Dk : Bool → K` with conjugate cups `s`, `r`
exchanged by the half-braiding, and `o` a simple unit of `K`. The states of `K` on a word
without empty leaves span at most `p ^ wlen` dimensions. Then the symmetric words of the corner of
`o` have an ordinary fibre (`exists_cornerFibre`, from Theorem 13.32,
`Tensor.Symmetry.ordinaryFibreStatement`): the cups and half-braidings carry over to the
self-adjoint ranges (`range_cups`, `range_exchanged`) and then to the corner (`Pair.cmp_cups`,
`Pair.cmp_exchanged`), and the size bound passes to the corner after removing the empty leaves
of a word (`trimW`, `trimIso`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Words

open CategoryTheory MonoidalCategory

/-- The word with its empty leaves removed (`none` when nothing is left). -/
def trimW {L : Type} : Word L → Option (Word L)
  | .empty => none
  | .letter a => some (.letter a)
  | .tensor X Y => match trimW X, trimW Y with
    | none, y => y
    | some x, none => some x
    | some x, some y => some (.tensor x y)

/-- The word of a trimmed word. -/
def optW {L : Type} : Option (Word L) → Word L
  | none => .empty
  | some w => w

/-- A word without empty leaves. -/
def NoEmpty {L : Type} : Word L → Prop
  | .empty => False
  | .letter _ => True
  | .tensor X Y => NoEmpty X ∧ NoEmpty Y

/-- A trimmed word has no empty factors. -/
theorem noEmpty_trimW {L : Type} : ∀ (U : Word L) {w : Word L}, trimW U = some w → NoEmpty w
  | .empty, _, h => by simp [trimW] at h
  | .letter a, w, h => by simp only [trimW, Option.some.injEq] at h; subst h; trivial
  | .tensor X Y, w, h => by
    have hX := @noEmpty_trimW L X
    have hY := @noEmpty_trimW L Y
    simp only [trimW] at h
    rcases hx : trimW X with _ | x <;> rcases hy : trimW Y with _ | y <;> rw [hx, hy] at h <;>
      simp only [Option.some.injEq, reduceCtorEq] at h
    · exact hY (h ▸ hy)
    · exact hX (h ▸ hx)
    · subst h; exact ⟨hX hx, hY hy⟩

/-- Trimming a word keeps its number of letters. -/
theorem wlen_trimW {L : Type} : ∀ U : Word L, Fibres.wlen (optW (trimW U)) = Fibres.wlen U
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    have hX := wlen_trimW X
    have hY := wlen_trimW Y
    simp only [trimW, Fibres.wlen]
    rcases hx : trimW X with _ | x <;> rcases hy : trimW Y with _ | y <;> rw [hx] at hX <;>
      rw [hy] at hY <;> simp only [optW, Fibres.wlen] at hX hY ⊢ <;> omega

variable {T : Type*} [Category T] [MonoidalCategory T] {L : Type} (F : L → T)

/-- The reading of a word is isomorphic to the reading of its trimmed word. -/
theorem trim_iso : ∀ U : Word L, Nonempty (real F U ≅ real F (optW (trimW U)))
  | .empty => ⟨Iso.refl _⟩
  | .letter _ => ⟨Iso.refl _⟩
  | .tensor X Y => by
    obtain ⟨eX⟩ := trim_iso X
    obtain ⟨eY⟩ := trim_iso Y
    simp only [trimW]
    rcases hx : trimW X with _ | x <;> rcases hy : trimW Y with _ | y <;> rw [hx] at eX <;>
      rw [hy] at eY
    · exact ⟨(eX ⊗ᵢ eY) ≪≫ λ_ _⟩
    · exact ⟨(eX ⊗ᵢ eY) ≪≫ λ_ _⟩
    · exact ⟨(eX ⊗ᵢ eY) ≪≫ ρ_ _⟩
    · exact ⟨eX ⊗ᵢ eY⟩

end SymPlGH.Decision.Spaces.Words

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {dK : MonoidalDagger K} {Dk : Bool → K} (Zk : CentralLetters Dk dK)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {r : 𝟙_ K ⟶ Dk false ⊗ Dk true} {s : 𝟙_ K ⟶ Dk true ⊗ Dk false}

/-- **Conjugate cups carry over to the self-adjoint ranges.** -/
theorem range_cups (hc : ConjugateCups K dK Dk r s) :
    ConjugateCups (TargetRanges dK) (DaggerKaroubi.monoidalDagger dK)
      (fun b => rangeLetter dK (Dk b)) (rngState dK r) (rngState dK s) := by
  constructor
  · apply DaggerKaroubi.underlying_injective
    change (𝟙 _ ≫ (λ_ (Dk true)).inv) ≫ (s ⊗ₘ 𝟙 (Dk true)) ≫
        (((𝟙 (Dk true) ⊗ₘ 𝟙 (Dk false)) ⊗ₘ 𝟙 (Dk true)) ≫ (α_ _ _ _).hom) ≫
        (𝟙 (Dk true) ⊗ₘ dK.adjoint r) ≫ ((𝟙 (Dk true) ⊗ₘ 𝟙 (𝟙_ K)) ≫ (ρ_ _).hom) = 𝟙 (Dk true)
    simp only [Category.id_comp, tensorHom_id, id_tensorHom, id_whiskerRight]
    exact hc.1
  · apply DaggerKaroubi.underlying_injective
    change (𝟙 _ ≫ (λ_ (Dk false)).inv) ≫ (r ⊗ₘ 𝟙 (Dk false)) ≫
        (((𝟙 (Dk false) ⊗ₘ 𝟙 (Dk true)) ⊗ₘ 𝟙 (Dk false)) ≫ (α_ _ _ _).hom) ≫
        (𝟙 (Dk false) ⊗ₘ dK.adjoint s) ≫ ((𝟙 (Dk false) ⊗ₘ 𝟙 (𝟙_ K)) ≫ (ρ_ _).hom) = 𝟙 (Dk false)
    simp only [Category.id_comp, tensorHom_id, id_tensorHom, id_whiskerRight]
    exact hc.2

/-- **The exchange of the cups carries over to the self-adjoint ranges.** -/
theorem range_exchanged (hex : s ≫ Zk.hb true (Dk false) = r) :
    rngState dK s ≫ (rangeLetters dK Zk).hb true (rangeLetter dK (Dk false)) = rngState dK r := by
  apply DaggerKaroubi.underlying_injective
  change s ≫ (Dk true ◁ 𝟙 (Dk false) ≫ Zk.hb true (Dk false)) = r
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, hex]

variable {o : 𝟙_ K ⟶ 𝟙_ K} [ho : Fact (UnitProj dK o)]

include Zk in
/-- **The size bound in the corner**: the states on a word span at most `p ^ wlen` dimensions
when the states of `K` on words without empty leaves do. -/
theorem corner_size (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y))
    (hunit : ScalarSimple (𝟙_ (Corner dK o))) {p : ℕ}
    (hK : ∀ w : Word Bool, NoEmpty w → Module.finrank ℂ (𝟙_ K ⟶ real Dk w) ≤ p ^ wlen w)
    (U : Word Bool) :
    Module.finrank ℂ (𝟙_ (Corner dK o) ⟶ real (cnL dK Dk o) U) ≤ p ^ wlen U := by
  obtain ⟨e⟩ := trim_iso (cnL dK Dk o) U
  rw [(Linear.homCongr ℂ (Iso.refl _) e).finrank_eq, ← wlen_trimW U]
  rcases ht : trimW U with _ | w
  · simp only [optW, wlen, pow_zero]
    change Module.finrank ℂ (𝟙_ (Corner dK o) ⟶ 𝟙_ (Corner dK o)) ≤ 1
    exact finrank_le_one (𝟙 _) fun f => (hunit.scalar f).imp fun c h => h.symm
  · simp only [optW]
    have := fin (𝟙_ K) (real Dk w)
    refine (LinearMap.finrank_le_finrank_of_injective
      (f := (Linear.rightComp ℂ (𝟙_ K) (cnIso dK Dk o w).hom).comp
        (Corner.underlyingLinear (𝟙_ (Corner dK o)) (real (cnL dK Dk o) w))) ?_).trans
      (hK w (noEmpty_trimW U ht))
    intro f g hfg
    apply Corner.underlying_injective
    exact (cancel_mono (cnIso dK Dk o w).hom).mp hfg

include Zk in
/-- **The ordinary fibre of a simple-unit corner** (for Lemma 43.8). -/
theorem exists_cornerFibre (rows : ∀ X : K, dK.toComplexDagger.RowState X)
    (fin : ∀ X Y : K, FiniteDimensional ℂ (X ⟶ Y)) (hc : ConjugateCups K dK Dk r s)
    (hex : s ≫ Zk.hb true (Dk false) = r) (hs : SimpleUnit dK o) {p : ℕ}
    (hK : ∀ w : Word Bool, NoEmpty w → Module.finrank ℂ (𝟙_ K ⟶ real Dk w) ≤ p ^ wlen w) :
    Nonempty (SymFibre (cmpLetters o (rangeLetters dK Zk)) (ccup o (rngState dK r))
      (ccup o (rngState dK s)) p) := by
  have hunit := Corner.unit_scalarSimple (d := dK) hs.ne_zero hs.minimal
  have hcc := cmp_cups (o := o) (range_cups hc)
  have hce := cmp_exchanged (o := o) (rangeLetters dK Zk) (range_exchanged Zk hex)
  have hsz := corner_size Zk fin hunit hK
  exact symFibre_of_statement SymPlGH.Tensor.Symmetry.ordinaryFibreStatement (Corner.rowState rows)
    (Corner.finiteDimensional fin) hunit (cmpLetters o (rangeLetters dK Zk)) hcc hce hsz

end SymPlGH.Decision.Spaces.Pair
