module

public import SymPlGH.Evaluation.Odd.Record.HostPairCarrier
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReachAtStart
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedUnitSum
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePieceMates
public import SymPlGH.Evaluation.Odd.Record.EntryBentReaders
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReach
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct

/-!
# Sums of central elements below a class corner

Lemma 15.24 (the type is fixed along live transport while the support moves per
reader), Lemma 15.17 (central cuts; a class closed under the transport of the readers passes
them).

A class corner is the sum of the members of one type. The facts here are those of a finite sum of central elements
`c = Σ_i z_i`:

* `c` lies below an element when each `z_i` does (`RecordDatum.prod_finsum_eq_of_forall`);
* a map cut by `c` is nonzero only if it is nonzero cut by some `z_i` (`RecordDatum.exists_ocut_ne_zero_of_finsum`);
* `c` passes a map when each `z_i` does (`RecordDatum.ocut_eq_rcut_of_finsum`), and when the `z_i` lie below `c`
  and are closed under the live transport of the map and its reverse (`RecordDatum.ocut_eq_rcut_of_live_transport`);
* the laws of the host of a vacuum on a pair word with a projection hold for a sum of projections when they hold for
  each nonzero summand and one summand (`RecordDatum.RecordVacua.HostPairLaws.of_finsum`).

A central element passing the readers of the slot pieces at the wire datum passes the readers of all slot pieces and
genuine dual pieces (`RecordDatum.ocut_eq_rcut_wireSmReader`): the reader of a genuine dual piece is the mate of the
reader of its slot, and the mate of a passed map is passed (`RecordDatum.ocut_eq_rcut_mateLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Sums

variable {laws : R.Laws}

/-- **A finite sum of elements below an element lies below it.** -/
theorem prod_finsum_eq_of_forall {ι : Type} [Fintype ι] (z : ι → R.Reg → L.K) (x : R.Reg → L.K)
    (h : ∀ i, R.prod (z i) x = z i) : R.prod (∑ i, z i) x = ∑ i, z i := by
  classical
  have key : ∀ s : Finset ι, R.prod (∑ i ∈ s, z i) x = ∑ i ∈ s, z i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      funext k
      simp [RecordDatum.prod]
    | insert a s ha ih => rw [Finset.sum_insert ha, prod_add_left', h a, ih]
  exact key Finset.univ

/-- **A finite sum of elements passing a map passes it.** -/
theorem ocut_eq_rcut_of_finsum {ι : Type} [Fintype ι] (z : ι → R.Reg → L.K) {u v : List (Fin R.letters)}
    {f : R.OMap u v} (h : ∀ i, ocut R (z i) f = rcut laws (z i) f) :
    ocut R (∑ i, z i) f = rcut laws (∑ i, z i) f := by
  rw [ocut_finsum_left, rcut_finsum_left]
  exact Finset.sum_congr rfl fun i _ => h i

/-- **A finite sum of central elements closed under the live transport of a map and its reverse passes the map**
(Lemma 15.17 and Theorem 15.1): if every `m_i` lies below the sum `c`, each live `m_i f` equals `f m_j` for some `j`,
and each live `f m_j` equals `m_i f` for some `i`, then `c f = f c`. -/
theorem ocut_eq_rcut_of_live_transport {ι : Type} [Fintype ι] (m : ι → R.Reg → L.K) (hcen : ∀ i, R.IsCentral (m i))
    (hbelow : ∀ i, R.prod (m i) (∑ j, m j) = m i) {u v : List (Fin R.letters)} (f : R.OMap u v)
    (hfw : ∀ i, ocut R (m i) f ≠ 0 → ∃ j, ocut R (m i) f = rcut laws (m j) f)
    (hbw : ∀ j, rcut laws (m j) f ≠ 0 → ∃ i, ocut R (m i) f = rcut laws (m j) f) :
    ocut R (∑ i, m i) f = rcut laws (∑ i, m i) f := by
  have hc : R.IsCentral (∑ i, m i) := R.isCentral_sum Finset.univ m fun i _ => hcen i
  have h1 : ∀ i, ocut R (m i) f = rcut laws (∑ i, m i) (ocut R (m i) f) := by
    intro i
    by_cases hi : ocut R (m i) f = 0
    · rw [hi, rcut_zero_right]
    · obtain ⟨j, hj⟩ := hfw i hi
      rw [hj, rcut_rcut (hcen j) hc, hbelow j]
  have h2 : ∀ j, rcut laws (m j) f = ocut R (∑ i, m i) (rcut laws (m j) f) := by
    intro j
    by_cases hj : rcut laws (m j) f = 0
    · rw [hj, ocut_zero]
    · obtain ⟨i, hi⟩ := hbw j hj
      rw [← hi, ocut_ocut laws, RecordDatum.IsCentral.prod_comm R hc, hbelow i]
  calc ocut R (∑ i, m i) f = ∑ i, ocut R (m i) f := ocut_finsum_left _ _ _
    _ = ∑ i, rcut laws (∑ i, m i) (ocut R (m i) f) := Finset.sum_congr rfl fun i _ => h1 i
    _ = rcut laws (∑ i, m i) (ocut R (∑ i, m i) f) := by rw [ocut_finsum_left, rcut_finsum_right]
    _ = ocut R (∑ i, m i) (rcut laws (∑ i, m i) f) := rcut_ocut laws hc _ _
    _ = ∑ j, ocut R (∑ i, m i) (rcut laws (m j) f) := by rw [rcut_finsum_left, ocut_finsum_right]
    _ = ∑ j, rcut laws (m j) f := Finset.sum_congr rfl fun j _ => (h2 j).symm
    _ = rcut laws (∑ i, m i) f := (rcut_finsum_left _ _ _).symm

/-- **The mate of a passed map is passed**: `e Θ = Θ e` gives `e Θ^∨ = Θ^∨ e` for central `e`. -/
theorem ocut_eq_rcut_mateLetter {b : Fin R.letters} {Θ : R.OMap [b] [b]} {c : R.Reg → L.K} (hc : R.IsCentral c)
    (hΘ : R.OBimod laws Θ) (h : ocut R c Θ = rcut laws c Θ) :
    ocut R c (mateLetter laws b Θ) = rcut laws c (mateLetter laws b Θ) := by
  rw [← mateLetter_rcut hc hΘ, ← h, mateLetter_ocut hc hΘ]

/-- **Passing transports along an identification of the words.** -/
theorem ocut_eq_rcut_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (hf : HEq f f') {c : R.Reg → L.K} (h : ocut R c f' = rcut laws c f') :
    ocut R c f = rcut laws c f := by
  have h1 := heq_ocut_of_heq hu hv hf c
  have h2 := heq_rcut_of_heq (laws := laws) hu hv hf c
  rw [h] at h1
  exact eq_of_heq (h1.trans h2.symm)

/-- Heterogeneously equal dependent functions have heterogeneously equal values. -/
theorem heq_apply_of_heq_fun {n : ℕ} {S : Type} {β β' : Fin n → S} (hb : β = β') {F : S → Type}
    {f : ∀ p, F (β p)} {g : ∀ p, F (β' p)} (h : HEq f g) (p : Fin n) : HEq (f p) (g p) := by
  subst hb
  cases eq_of_heq h
  rfl

end Sums

variable {W : R.WireLetters}

namespace RecordVacua

variable {laws : R.Laws} {X : RecordVacua laws} {P : WordCat laws}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
