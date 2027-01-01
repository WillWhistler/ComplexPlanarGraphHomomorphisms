module

public import SymPlGH.Even.Direct.Even.EvenRouteAssembly
public import SymPlGH.Even.Direct.RecordBankLedgers

/-!
# The ledgers of the record field and the scale of the even route

Lemmas 14.37 and 14.38 (the fixed constants, of which the scalar `c` is a product, lie in a finitely generated group
`S_D` of units of a finite set of primes), Lemmas 14.34, 14.37 and 14.38 (Section 14), Lemma 14.37 (the scales of the
island owners), with Lemma 17.29.

The record lives in an exact number field `L` reached from the field of the datum by `ι`. The image by `ι` of the
`S`-units of the datum is finitely generated, so it lies in the units of a finite set of primes of `L`; these units
carry a faithful ledger, and the ledger of the datum maps into it compatibly with `ι` (`exists_routeLedger`). Finitely
many nonzero numbers of `L` join the image before the primes are chosen, so each of them is a value of the ledger
(`exists_routeLedger_covering`, Lemma 14.37). An island owner is read through its recipe with node
scale `1` (Lemma 14.37, the constants of the island are inside the recipe), so the scale of the
expansion is `1` (`routeScale_one`) and
its ledger program is the constant unit (`routeScaleProgram_val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open scoped NumberField

/-- The torsion of the `S`-units of a number field is finite. -/
theorem finite_torsion_sUnit (L : Type) [Field L] [NumberField L]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))) :
    Finite (CommGroup.torsion (S.unit L)) := by
  let N := SymPlGH.Decision.Arithmetic.torsionExp (Module.finrank ℚ L)
  have hN : NeZero N := ⟨(SymPlGH.Decision.Arithmetic.torsionExp_pos _).ne'⟩
  let f : CommGroup.torsion (S.unit L) → rootsOfUnity N L := fun t =>
    ⟨((t : S.unit L) : Lˣ), by
      rw [mem_rootsOfUnity]
      have ht : IsOfFinOrder (((t : S.unit L) : Lˣ) : L) :=
        ((Function.Injective.isOfFinOrder_iff (f := (Units.coeHom L).comp (S.unit L).subtype)
          (Units.val_injective.comp Subtype.val_injective)).mpr t.2)
      exact Units.ext (by
        simpa using SymPlGH.Decision.Arithmetic.pow_torsionExp_eq_one le_rfl ht)⟩
  refine Finite.of_injective f fun a b h => ?_
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : rootsOfUnity N L => (x : Lˣ)) h

/-- **A ledger of the record field covering finitely many numbers** (Lemmas 14.37 and 14.38): for a field map
`ι` of number fields, a ledger of the `S`-units of the source and a finite set `F` of nonzero numbers of the target,
there are a finite set of primes of the target, a faithful ledger of its units, a homomorphism of ledgers `φ` with
`S_L(φ l) = ι(S(l))`, and every number of `F` is a value of the ledger. -/
theorem exists_routeLedger_covering {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (ι : K →+* L)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (hS : S.Finite)
    {G : Type} [CommGroup G] {k : ℕ} (embedding : ScalarLedger G k →* S.unit K) (F : Set L) (hF : F.Finite)
    (h0 : (0 : L) ∉ F) :
    ∃ (units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))) (_ : units.Finite)
      (G' : Type) (_ : CommGroup G') (_ : Fintype (CommGroup.torsion G')) (k' : ℕ)
      (ledgerEmbedding : ScalarLedger G' k' →* units.unit L) (φ : ScalarLedger G k →* ScalarLedger G' k'),
      Function.Injective ledgerEmbedding ∧
        (∀ l, (((ledgerEmbedding (φ l) : units.unit L) : Lˣ) : L) = ι (((embedding l : S.unit K) : Kˣ) : K)) ∧
        ∀ s ∈ F, ∃ g, (((ledgerEmbedding g : units.unit L) : Lˣ) : L) = s := by
  classical
  let H : Subgroup Lˣ := ((Units.map ι.toMonoidHom).comp (S.unit K).subtype).range
  let U : Set Lˣ := {u | (u : L) ∈ F}
  have hU : U.Finite := hF.preimage (fun a _ b _ h => Units.val_injective h)
  have sfg : Group.FG (S.unit K) := (Group.fg_iff_subgroup_fg _).mpr (numberField_sUnit_subgroup_fg K S hS)
  have hfg : H.FG := (Group.fg_iff_subgroup_fg H).mp inferInstance
  have hUfg : (Subgroup.closure U).FG := (Subgroup.fg_iff _).mpr ⟨U, rfl, hU⟩
  obtain ⟨S', hS', hle⟩ :=
    SymPlGH.UnitEquation.fg_numberField_subgroup_le_finite_sUnits L (H ⊔ Subgroup.closure U) (hfg.sup hUfg)
  have gfg : Group.FG (S'.unit L) :=
    (Group.fg_iff_subgroup_fg _).mpr (numberField_sUnit_subgroup_fg L S' hS')
  obtain ⟨k', _, e, _⟩ := exists_scalarLedgerEquiv (S'.unit L)
  have tors := finite_torsion_sUnit L S'
  let f : ScalarLedger G k →* S'.unit L :=
    { toFun := fun l => ⟨Units.map ι.toMonoidHom (embedding l), hle (Subgroup.mem_sup_left ⟨embedding l, rfl⟩)⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  refine ⟨S', hS', S'.unit L, inferInstance, Fintype.ofFinite _, k', e.toMonoidHom,
    e.symm.toMonoidHom.comp f, e.injective, fun l => ?_, fun s hs => ?_⟩
  · simp [f]
  · have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
    have hu : Units.mk0 s hs0 ∈ H ⊔ Subgroup.closure U :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (show ((Units.mk0 s hs0 : Lˣ) : L) ∈ F from hs))
    exact ⟨e.symm ⟨Units.mk0 s hs0, hle hu⟩, by simp⟩

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The scale of the expansion is one** when every island owner is read with node scale `1` (Lemma 14.37). -/
theorem routeScale_one {L : PlanarCounting.Statement.ExactFieldPresentation} [StarRing L.K] (T : ReplayTable L.K)
    (p : MacroState) : EvenDatumCore.routeScale T (fun _ _ => (1 : L.K)) p = 1 := by
  unfold EvenDatumCore.routeScale
  apply List.prod_eq_one
  intro c hc
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  unfold nodeScale
  split
  · rfl
  · split <;> rfl

/-- The ledger program of the scale of the expansion: the constant unit. -/
def routeScaleProgram (G' : Type) [CommGroup G'] [Fintype (CommGroup.torsion G')] (k' : ℕ) :
    Program (Input D) (ScalarLedger G' k') (InputBits D) (scalarLedgerBits G' k') :=
  constant (InputBits D) (scalarLedgerBits G' k') 1

/-- **The scale of the expansion read in the ledger** (Lemmas 14.37 and 14.38). -/
theorem routeScaleProgram_val {L : PlanarCounting.Statement.ExactFieldPresentation} [NumberField L.K] [StarRing L.K]
    (T : ReplayTable L.K) (units : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L.K)))
    {G' : Type} [CommGroup G'] [Fintype (CommGroup.torsion G')] {k' : ℕ}
    (ledgerEmbedding : ScalarLedger G' k' →* units.unit L.K) (p : MacroState) (x : Input D) :
    EvenDatumCore.routeScale T (fun _ _ => (1 : L.K)) p =
      ((ledgerEmbedding ((routeScaleProgram (D := D) G' k').run x)).val : L.K) := by
  rw [routeScale_one]
  simp [routeScaleProgram]

end SymPlGH.Record.Direct
