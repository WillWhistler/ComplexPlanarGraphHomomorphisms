module

public import SymPlGH.Structure.Primary.FieldLinkExponents
public import SymPlGH.Structure.Primary.FieldChain

/-!
# Legal palette networks of the four-cycle chains

Lemma 10.3, for the chains of Lemma 10.5. In a connected field network every
choice of `σ` satisfying the vertex laws on the odd factor extends, by a flow on the
two-power factor, to a legal palette network whose first port carries residue `1`
(`exists_legal_flow`). For the field network of a chain (`chainNetwork`), the exponents
`σ = 1, -1` from the orientation and conjugation of each edge satisfy these laws: the
edges come in pairs of opposite conjugation with the same ends (`chain_sigma_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom
open scoped Classical BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n) {q : ℕ} (P : Presentation q q)

/-- **Residues by a flow.** In a connected field network, exponents with residues `σ` on the
odd factor satisfying the vertex laws extend, by a flow on the two-power factor, to a legal
palette network in which the half-edges at the port `first` have residues summing to `1`. -/
theorem exists_legal_flow (R : ResiduePalette P) {o T : ℕ} [NeZero T]
    (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
    (σ : N.H → ℕ) (mark : N.M → List (Fin P.leftFields.length))
    (hσold : ∀ v : N.V, ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v),
      (σ h : ZMod (Nat.gcd o R.rightOrder)) = 0)
    (hσmid : ∀ μ, ((PlaneNetwork.markGrade R false (mark μ) : ℕ) : ZMod (Nat.gcd o R.leftOrder)) =
      ∑ h ∈ Finset.univ.filter (fun h => N.mid h = μ), (σ h : ZMod (Nat.gcd o R.leftOrder)))
    (connected : ∀ μ μ', Relation.EqvGen N.ShareOld μ μ')
    (incident : ∀ w : Fin n ⊕ N.V, ∃ h, N.halfEnd h = w) (first last : Fin n) (hfl : first ≠ last) :
    ∃ f : N.H → ZMod T,
      (N.linkNetwork P (fun h => crtExp hco (σ h) (f h).val)
        (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) mark).Legal R ∧
      ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inl first), f h = 1 ∧
      ∀ v : N.V, ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v), f h = 0 := by
  let demand : (Fin n ⊕ N.V) ⊕ N.M → ZMod T :=
    Sum.elim (Sum.elim (fun i => if i = first then -1 else 0) (fun _ => 0))
      (fun μ => ((PlaneNetwork.markGrade R false (mark μ) : ℕ) : ZMod T) - N.linksOut μ + N.linksIn μ)
  obtain ⟨f, hf⟩ := N.exists_halfFlow connected incident last demand
  have old (v : N.V) : ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v), f h = 0 := by
    have := hf (.inl (.inr v)) (by simp)
    rw [divergence_old] at this
    simpa [demand] using this
  refine ⟨f, N.linkNetwork_legal_of_flow P R hco hleft hright σ f mark hσold old hσmid
    (fun μ => ?_), ?_, old⟩
  · have := hf (.inr μ) (by simp)
    rw [divergence_mid] at this
    simp only [demand, Sum.elim_inr] at this
    rw [this]
    ring
  · have := hf (.inl (.inl first)) (by simpa using hfl)
    rw [divergence_old] at this
    simpa [demand] using this

end FieldNetwork

/-- The field network of a two-terminal graph with conjugation marks. -/
abbrev gadgetNetwork (C : Chain) (plane : TwoTerminal.PlanarEdgeGadget C.H) : FieldNetwork 2 :=
  FieldNetwork.ofGadget C.H plane

/-- **The field network of the chain of `k + 1` steps.** -/
abbrev chainNetwork (k : ℕ) : FieldNetwork 2 := gadgetNetwork (chain k) (chain_plane k)

section Gadget

variable (C : Chain) (plane : TwoTerminal.PlanarEdgeGadget C.H)

/-- The half end of the gadget network is the gadget end. -/
theorem gadgetNetwork_halfEnd (h : C.E × Bool) :
    (gadgetNetwork C plane).halfEnd h = gadgetOld (gadgetEnd C.H h) := rfl

/-- Every vertex of the gadget network is a half end. -/
theorem gadgetNetwork_incident (inc : GadgetIncident C.H) (w : Fin 2 ⊕ C.I) :
    ∃ h, (gadgetNetwork C plane).halfEnd h = w := by
  have surj : ∃ u : Bool ⊕ C.I, gadgetOld u = w := by
    rcases w with k | v
    · refine ⟨.inl (k = 1), ?_⟩
      fin_cases k <;> rfl
    · exact ⟨.inr v, rfl⟩
  obtain ⟨u, rfl⟩ := surj
  obtain ⟨p, hp⟩ := inc u
  exact ⟨p, by rw [gadgetNetwork_halfEnd, hp]⟩

/-- Every inner vertex of the gadget network is an old end of a half edge. -/
theorem gadgetNetwork_degree (inc : GadgetIncident C.H) (v : C.I) :
    ∃ h : C.E × Bool, (gadgetNetwork C plane).old h = .inr v :=
  gadgetNetwork_incident C plane inc (.inr v)

/-- Every edge of the gadget network is the middle of a half edge. -/
theorem gadgetNetwork_midDegree (μ : C.E) : ∃ h : C.E × Bool, (gadgetNetwork C plane).mid h = μ :=
  ⟨(μ, false), rfl⟩

/-- The two halves of an edge. -/
theorem filter_fst_eq_pair {E : Type} [Fintype E] [DecidableEq E] (μ : E)
    {dec : DecidablePred fun h : E × Bool => h.1 = μ} :
    @Finset.filter _ (fun h => h.1 = μ) dec Finset.univ = {(μ, false), (μ, true)} := by
  ext ⟨ν, b⟩
  rw [Finset.mem_filter]
  cases b <;> simp [eq_comm]

/-- The half-edges at a midpoint of a gadget network are its two halves. -/
theorem gadgetNetwork_mid_filter (μ : C.E)
    {dec : DecidablePred fun h : C.E × Bool => (gadgetNetwork C plane).mid h = μ} :
    @Finset.filter _ (fun h => (gadgetNetwork C plane).mid h = μ) dec Finset.univ = {(μ, false), (μ, true)} := by
  ext ⟨ν, b⟩
  rw [Finset.mem_filter]
  change (_ ∧ ν = μ) ↔ _
  cases b <;> simp [eq_comm]

/-- The middles of a connected gadget network are joined through shared old vertices. -/
theorem gadgetNetwork_connected (conn : GadgetConnected C.H) (μ μ' : C.E) :
    Relation.EqvGen (gadgetNetwork C plane).ShareOld μ μ' := by
  induction conn μ μ' with
  | rel a c h =>
    obtain ⟨b, b', hb⟩ := h
    exact .rel _ _ ⟨(a, b), (c, b'), rfl, rfl,
      by rw [gadgetNetwork_halfEnd, gadgetNetwork_halfEnd, hb]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Gadget

/-- The odd residue of a half-edge: `1` at the tail and `-1` at the head of an edge of `L`,
the reverse for a conjugate edge. -/
def gadgetSigma (o : ℕ) (C : Chain) (h : C.E × Bool) : ℕ := if C.conj h.1 = h.2 then 1 else o - 1

/-- The gadget sign is 1 on a half edge whose side matches the conjugation flag and `-1` otherwise. -/
theorem gadgetSigma_cast {o : ℕ} [NeZero o] (C : Chain) (h : C.E × Bool) :
    ((gadgetSigma o C h : ℕ) : ZMod o) = if C.conj h.1 = h.2 then 1 else -1 := by
  unfold gadgetSigma
  split_ifs
  · simp
  · rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self]
    simp

/-- **The vertex laws on the odd factor** at the old vertices of a chain. -/
theorem chain_sigma_old {o : ℕ} [NeZero o] (k : ℕ) (v : (chain k).I) :
    ∑ h ∈ Finset.univ.filter (fun h => (chainNetwork k).halfEnd h = .inr v),
      ((gadgetSigma o (chain k) h : ℕ) : ZMod o) = 0 := by
  refine Finset.sum_involution (fun h _ => (Chain.partner k h.1, h.2)) (fun h _ => ?_)
    (fun h _ _ => ?_) (fun h hh => ?_) (fun h _ => ?_)
  · rw [gadgetSigma_cast, gadgetSigma_cast, chain_partner_conj]
    rcases h with ⟨e, b⟩
    cases (chain k).conj e <;> cases b <;> simp
  · intro same
    have := congrArg (fun h => (chain k).conj h.1) same
    simp only [chain_partner_conj] at this
    cases hc : (chain k).conj h.1 <;> simp [hc] at this
  · rw [Finset.mem_filter] at hh ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [gadgetNetwork_halfEnd, chain_partner_end, ← gadgetNetwork_halfEnd (chain k) (chain_plane k)]
    exact hh.2
  · exact Prod.ext (chain_partner_involutive k h.1) rfl

end SymPlGH.Structure.Primary
