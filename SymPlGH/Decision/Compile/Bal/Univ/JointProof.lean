module

public import SymPlGH.Decision.Compile.Bal.Univ.ModelRead
public import SymPlGH.Decision.Compile.Bal.Univ.Notation

/-!
# Jointly faithful ordinary readings of a model at a general reference

Lemma 43.1, ordinary fibres and their sizes: in `𝒮` the unit's endomorphisms make
up a commutative matrix star algebra over `K`. By naturality with the unit, each of its minimal projections
acts the same way on either side of any object. Restricting to a summand is a monoidal operation, and the
restrictions, of which there are at most `k`, are jointly faithful. ... Each summand is rigid with
simple unit. Theorem 13.32 applies to
each summand. The exchanged cups give ordinary coordinates with standard cups, with dimension
from `0` to `p` by the permutation Gram bound there. Thus there are at most `k` ordinary readings
which jointly detect equality (Theorem 13.32).

The generated maps of data in a model form a monoidal dagger category with faithful positive
functionals and finite-dimensional Hom spaces; its unit is the orthogonal sum of at most
`dim End(1) ≤ k` simple units `o_i` (`Pair.exists_simpleUnits`, `Model.finrank_genUnit_le`). At each
`o_i` the corner has an ordinary fibre in a dimension at most `p = dim D` (`Pair.exists_cornerFibre`
with `Model.finrank_genStates_le`), which reads the value of every diagram expression as its flat
ordinary value with the given maps read at the corner (`Model.ov_rd`); the reading extends linearly
to all maps between the words (`Model.corner_reading`). A generated map read as zero at every
corner is killed by every `o_i`, hence by `Σ o_i = 1` (`Model.jointFibres`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Spaces.Pair Univ

attribute [local instance] SymPlGH.karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

namespace Model

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

open scoped Notation.W Notation.dG

/-- The action of a finite sum of unit endomorphisms is the sum of the actions. -/
theorem lactK_sum {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K]
    [MonoidalPreadditive K] {ι : Type*} (t : Finset ι) (o : ι → (𝟙_ K ⟶ 𝟙_ K)) (X : K) :
    lact (∑ i ∈ t, o i) X = ∑ i ∈ t, lact (o i) X := by
  simp only [lact, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The identity of the unit acts as the identity. -/
theorem lactK_one {K : Type*} [Category K] [MonoidalCategory K] (X : K) : lact (𝟙 (𝟙_ K)) X = 𝟙 X := by
  simp [lact]

variable (hD : Dt.Matches) (hS : M.SlotsRead) (hsym : s.SymChecks A) (hok : s.SymShapeOK)
  (hA : s.ActionChecks A)

/-- The faithful positive functionals of the generated maps. -/
def genRows : ∀ X : GenCat M.d Dt.gens, (dG).toComplexDagger.RowState X :=
  SymCat.rowState _ (FlatCat.rowState M.r)

/-- The spaces of maps of the generated category are finite dimensional. -/
theorem gen_fin : ∀ X Y : GenCat M.d Dt.gens, FiniteDimensional ℂ (X ⟶ Y) :=
  SymCat.finiteDimensional _ (FlatCat.finiteDimensional M.r)

include hD hS hsym hok hA in
/-- **The ordinary reading of one simple-unit corner**: a dimension at most `p`, a table of the
given maps boxed in the sizes of their words, and a linear reading of the maps between words
carrying every diagram value to its flat ordinary value; a symmetric map read as zero is killed by
the action of the simple unit. -/
theorem corner_reading (o : 𝟙_ (GenCat M.d Dt.gens) ⟶ 𝟙_ (GenCat M.d Dt.gens)) (hs : SimpleUnit (dG) o) :
    ∃ (n : ℕ) (T : ℕ → FM) (Φ : ∀ U V : Word s.Sym, (real M.D U ⟶ real M.D V) →ₗ[ℂ] FM),
      n ≤ s.dim 0 ∧
      (∀ k < s.ugens.length, gkind s.ugens k = 0 →
        Boxed (sz n (gtgt s.ugens k)) (sz n (gsrc s.ugens k)) (T k)) ∧
      (∀ U V, ∀ (f : real M.D U ⟶ real M.D V) (hf : f ∈ Dt.sym.S U V), Φ U V f = 0 →
        gB hok.nsym (⟨f, hf⟩ : W⟨U⟩ ⟶ W⟨V⟩) ≫ lact o _ = 0) ∧
      ∀ (u : UTm) (U V : Word s.Sym) (f : real M.D U ⟶ real M.D V), M.tv u = some ⟨U, V, f⟩ →
        ov n s.ugens (otab n s.ugens T) u = some (wordB U, wordB V, Φ U V f) := by
  have : Fact (UnitProj (dG) o) := ⟨hs.proj⟩
  obtain ⟨φ⟩ := exists_cornerFibre (genZ hD hS hsym hok) (genRows (Dt := Dt)) (gen_fin (Dt := Dt))
    (gen_cups hD hS hsym hok) (gen_exchanged hD hS hsym hok) hs
    (fun w hw => finrank_genStates_le hA hok w hw)
  have hext : ∀ U V : Word s.Sym, ∃ g : (real M.D U ⟶ real M.D V) →ₗ[ℂ] FM,
      g.comp (Dt.sym.S U V).subtype = rdL hD hS hsym hok φ (U := U) (V := V) :=
    fun U V => LinearMap.exists_extend _
  choose Φ hΦ using hext
  have hval : ∀ U V (f : real M.D U ⟶ real M.D V) (hf : f ∈ Dt.sym.S U V),
      Φ U V f = rdL hD hS hsym hok φ (⟨f, hf⟩ : W⟨U⟩ ⟶ W⟨V⟩) := fun U V f hf =>
    LinearMap.congr_fun (hΦ U V) ⟨f, hf⟩
  refine ⟨symDim φ, Ttab hD hS hsym hok φ, Φ, symDim_le φ, ?_, ?_, ?_⟩
  · intro k hk _
    have hk' : k < s.allSym.length := by rwa [ugens_length] at hk
    rw [gtgt_ugens hok.nsym hk', gsrc_ugens hok.nsym hk']
    simp only [Ttab, hk', ↓reduceDIte, rdL_apply]
    exact boxed_matFM _
  · intro U V f hf h0
    rw [hval U V f hf, rdL_apply] at h0
    have h1 := matFM_injective (h0.trans matFM_zero.symm)
    unfold rdM at h1
    have h2 := wordRead_injective φ _ _ (h1.trans (map_zero _).symm)
    exact comp_lact_of_cnMap_eq_zero (genZ hD hS hsym hok) _ h2
  · intro u U V f h
    obtain ⟨hx, e⟩ := ov_rd hD hS hsym hok φ u ⟨U, V, f⟩ h
    rw [e, hval U V f hx]

include hD hS hsym hok hA in
/-- **At most `k` jointly faithful ordinary readings** of the symmetric maps of data in a model
(Lemma 43.1). -/
theorem jointFibres_of_slots : M.JointFibres Dt := by
  obtain ⟨a, o, hsu, -, hsum, hle⟩ := exists_simpleUnits (genRows (Dt := Dt)) (gen_fin (Dt := Dt))
  have H := fun i => corner_reading hD hS hsym hok hA (o i) (hsu i)
  choose n T Φ hn hbox hvan hval using H
  refine ⟨a, n, T, Φ, hle.trans (finrank_genUnit_le hA), hn, hbox, ?_, fun u U V f h i => hval i u U V f h⟩
  intro U V f hf h0
  have hz : gB hok.nsym (⟨f, hf⟩ : W⟨U⟩ ⟶ W⟨V⟩) = 0 := by
    rw [← Category.comp_id (gB hok.nsym _), ← lactK_one, ← hsum, lactK_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => hvan i U V f hf (h0 i)
  have hz' : (⟨f, hf⟩ : W⟨U⟩ ⟶ W⟨V⟩) = 0 := by
    have := congrArg (fun g => (eU hok.nsym U).inv ≫ g ≫ (eU hok.nsym V).hom) hz
    simpa [gB_apply] using this
  exact congrArg Subtype.val hz'

/-- **Jointly faithful ordinary readings of a model** (Lemma 43.1):
data read from a shape with the two symmetric letters and the cups listed first,
passing the listed checks, the action checks and the checks of the symmetry, have at most `k`
jointly faithful ordinary readings in dimensions at most `p`. -/
theorem jointFibres (M : Model s A) {Dt : M.WData} (hD : Dt.Matches) (hc : M.ListedChecksAt Dt)
    (hA : s.ActionChecks A) (hsym : s.SymChecks A) (hok : s.SymShapeOK) : M.JointFibres Dt :=
  jointFibres_of_slots hD hc.slots hsym hok hA

end Model

end SymPlGH.Decision.Compile.Bal
