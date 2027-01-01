module

public import SymPlGH.Structure.Primary.FieldLinkFlow
public import Mathlib.Data.Nat.ModEq

/-!
# Exponents of the palette network of a field network

Lemma 10.3. With `o` odd and `T` a power of two, an exponent is chosen
by the Chinese remainder theorem from its residue on the odd factor and its residue on the
two-power factor (`crtExp`). The half-edges carry `σ` on the odd factor (the orientation of
the edge of `L`) and a flow `f` on the two-power factor; the links carry `0` and `1, -1`.
The residue law of the palette follows from the signed condition of the field network on the
odd factor and from the divergence of the flow on the two-power factor
(`linkNetwork_legal_of_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted
open scoped Classical BigOperators

/-- The exponent with residue `a` modulo `o` and `b` modulo `T`. -/
def crtExp {o T : ℕ} (hco : Nat.Coprime o T) (a b : ℕ) : ℕ := (Nat.chineseRemainder hco a b).val

/-- The CRT exponent is the first exponent modulo `o`. -/
theorem crtExp_left {o T : ℕ} (hco : Nat.Coprime o T) (a b : ℕ) :
    ((crtExp hco a b : ℕ) : ZMod o) = a :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.chineseRemainder hco a b).property.1

/-- The CRT exponent is the second exponent modulo `T`. -/
theorem crtExp_right {o T : ℕ} (hco : Nat.Coprime o T) (a b : ℕ) :
    ((crtExp hco a b : ℕ) : ZMod T) = b :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.chineseRemainder hco a b).property.2

/-- The CRT exponent reduces to the first residue modulo divisors of the first modulus. -/
theorem crtExp_left_dvd {o T d : ℕ} (hco : Nat.Coprime o T) (hd : d ∣ o) (a b : ℕ) :
    ((crtExp hco a b : ℕ) : ZMod d) = a :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.chineseRemainder hco a b).property.1.of_dvd hd)

/-- A natural number vanishing modulo two coprime numbers vanishes modulo every divisor of
their product. -/
theorem mod_eq_zero_of_casts {o T k x : ℕ} (hco : Nat.Coprime o T) (hk : k ∣ o * T)
    (ho : (x : ZMod o) = 0) (hT : (x : ZMod T) = 0) : x % k = 0 := by
  have h1 : x ≡ 0 [MOD o] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ho)
  have h2 : x ≡ 0 [MOD T] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hT)
  have h := ((Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩).of_dvd hk
  simpa [Nat.ModEq] using h

/-- A divisor of the product of two coprime numbers is the product of its common divisors with
them. -/
theorem gcd_mul_gcd_of_dvd {o T k : ℕ} (hco : Nat.Coprime o T) (hk : k ∣ o * T) :
    Nat.gcd o k * Nat.gcd T k = k := by
  rw [Nat.gcd_comm o k, Nat.gcd_comm T k, ← Nat.Coprime.gcd_mul k hco, Nat.gcd_eq_left hk]

/-- Equality modulo the common divisor with `o` and modulo `T` gives equality modulo `k`. -/
theorem mod_eq_of_gcd_casts {o T k x y : ℕ} (hco : Nat.Coprime o T) (hk : k ∣ o * T)
    (ho : (x : ZMod (Nat.gcd o k)) = y) (hT : (x : ZMod T) = y) : x % k = y % k := by
  have h1 : x ≡ y [MOD Nat.gcd o k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp ho
  have h2 : x ≡ y [MOD Nat.gcd T k] :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mp hT).of_dvd (Nat.gcd_dvd_left T k)
  have cop : Nat.Coprime (Nat.gcd o k) (Nat.gcd T k) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left o k) (Nat.gcd_dvd_left T k) hco
  have := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h1, h2⟩
  rwa [gcd_mul_gcd_of_dvd hco hk] at this

/-- Vanishing modulo the common divisor with `o` and modulo `T` gives vanishing modulo `k`. -/
theorem mod_eq_zero_of_gcd_casts {o T k x : ℕ} (hco : Nat.Coprime o T) (hk : k ∣ o * T)
    (ho : (x : ZMod (Nat.gcd o k)) = 0) (hT : (x : ZMod T) = 0) : x % k = 0 := by
  have := mod_eq_of_gcd_casts (y := 0) hco hk (by simpa using ho) (by simpa using hT)
  simpa using this

/-- A residue identity modulo `o` holds modulo every divisor of `o`. -/
theorem zmod_sum_cast_of_dvd {ι : Type} (s : Finset ι) (g : ι → ℕ) (c : ℕ) {o d : ℕ} (hd : d ∣ o)
    (h : ∑ i ∈ s, (g i : ZMod o) = c) : ∑ i ∈ s, (g i : ZMod d) = c := by
  have := congrArg (ZMod.castHom hd (ZMod d)) h
  simpa [map_sum] using this

/-- An identity between a residue and a sum of residues modulo `o` holds modulo every divisor
of `o`. -/
theorem zmod_eq_sum_cast_of_dvd {ι : Type} (s : Finset ι) (g : ι → ℕ) (x : ℕ) {o d : ℕ} (hd : d ∣ o)
    (h : (x : ZMod o) = ∑ i ∈ s, (g i : ZMod o)) : (x : ZMod d) = ∑ i ∈ s, (g i : ZMod d) := by
  have := congrArg (ZMod.castHom hd (ZMod d)) h
  simpa [map_sum] using this

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n) {q : ℕ} (P : Presentation q q)

/-- The divergence at an old vertex is minus the sum over its half edges. -/
theorem divergence_old {R : Type} [AddCommGroup R] (f : N.H → R) (v : Fin n ⊕ N.V) :
    divergence N.flowSrc N.flowDst f (.inl v) =
      -∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = v), f h := by
  unfold divergence
  simp [Finset.sum_filter, flowSrc, flowDst]

/-- The divergence at a middle vertex is the sum over its half edges. -/
theorem divergence_mid {R : Type} [AddCommGroup R] (f : N.H → R) (μ : N.M) :
    divergence N.flowSrc N.flowDst f (.inr μ) =
      ∑ h ∈ Finset.univ.filter (fun h => N.mid h = μ), f h := by
  unfold divergence
  simp [Finset.sum_filter, flowSrc, flowDst]

/-- A half-edge ends at an old vertex exactly when its end is that vertex. -/
theorem halfDst_eq_old (h : N.H) (v : N.V) :
    halfDst (M := N.M) N.old h = (.inr (.inl v) : Fin n ⊕ (N.V ⊕ N.M)) ↔ N.halfEnd h = .inr v := by
  show oldVertex (N.halfEnd h) = _ ↔ _
  generalize N.halfEnd h = w
  cases w <;> simp [oldVertex]

/-- A half edge never ends at a middle vertex. -/
theorem halfDst_ne_mid (h : N.H) (μ : N.M) :
    halfDst (M := N.M) N.old h ≠ (.inr (.inr μ) : Fin n ⊕ (N.V ⊕ N.M)) := by
  show oldVertex (N.halfEnd h) ≠ _
  generalize N.halfEnd h = w
  cases w <;> simp [oldVertex]

/-- The number of links leaving the midpoint `μ`. -/
def linksOut (μ : N.M) : ℕ := (Finset.univ.filter (fun a : N.InnerLink => N.linkSrcMid a = μ)).card

/-- The number of links entering the midpoint `μ`. -/
def linksIn (μ : N.M) : ℕ := (Finset.univ.filter (fun a : N.InnerLink => N.linkDstMid a = μ)).card

/-- The weighted degree of a middle vertex is the sum of its half edge exponents plus the link
    exponents times its outgoing and incoming links. -/
theorem linkNetwork_degree_mid (bexp : N.H → ℕ) (c : ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (μ : N.M) :
    (N.linkNetwork P bexp (fun _ => c) mark).weightedDegree (.inr (.inr μ)) =
      ∑ h ∈ Finset.univ.filter (fun h => N.mid h = μ), bexp h +
        c.1 * N.linksOut μ + c.2 * N.linksIn μ := by
  rw [linkNetwork_degree]
  have links : (∑ a : N.InnerLink,
      ((if (N.linkNetwork P bexp (fun _ => c) mark).src (N.linkEdgeEquiv.symm (.inr a)) =
          (.inr (.inr μ) : Fin n ⊕ (N.V ⊕ N.M)) then c.1 else 0) +
        (if (N.linkNetwork P bexp (fun _ => c) mark).dst (N.linkEdgeEquiv.symm (.inr a)) =
          (.inr (.inr μ) : Fin n ⊕ (N.V ⊕ N.M)) then c.2 else 0))) =
      ∑ a : N.InnerLink, ((if N.linkSrcMid a = μ then c.1 else 0) +
        (if N.linkDstMid a = μ then c.2 else 0)) :=
    Finset.sum_congr rfl fun a _ => by
      rw [N.linkSrcMid_spec P bexp (fun _ => c) mark, N.linkDstMid_spec P bexp (fun _ => c) mark]
      simp
  erw [links]
  simp only [N.halfDst_ne_mid, ite_false, add_zero, Finset.sum_add_distrib, Sum.inr.injEq,
    linksOut, linksIn, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
    smul_eq_mul]
  ring

/-- **Legality from residues.** The exponents chosen by `crtExp` from `σ` on the odd factor
and a flow `f` on the two-power factor make the palette network legal, once the residues
satisfy the vertex laws of the field network. -/
theorem linkNetwork_legal_of_flow (R : ResiduePalette P) {o T : ℕ} [NeZero T]
    (hco : Nat.Coprime o T) (hleft : R.leftOrder ∣ o * T) (hright : R.rightOrder ∣ o * T)
    (σ : N.H → ℕ) (f : N.H → ZMod T) (mark : N.M → List (Fin P.leftFields.length))
    (hσold : ∀ v : N.V, ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v),
      (σ h : ZMod (Nat.gcd o R.rightOrder)) = 0)
    (hfold : ∀ v : N.V, ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v), f h = 0)
    (hσmid : ∀ μ, ((PlaneNetwork.markGrade R false (mark μ) : ℕ) : ZMod (Nat.gcd o R.leftOrder)) =
      ∑ h ∈ Finset.univ.filter (fun h => N.mid h = μ), (σ h : ZMod (Nat.gcd o R.leftOrder)))
    (hfmid : ∀ μ, ((PlaneNetwork.markGrade R false (mark μ) : ℕ) : ZMod T) =
      ∑ h ∈ Finset.univ.filter (fun h => N.mid h = μ), f h + N.linksOut μ - N.linksIn μ) :
    (N.linkNetwork P (fun h => crtExp hco (σ h) (f h).val)
      (fun _ => (crtExp hco 0 1, crtExp hco 0 (T - 1))) mark).Legal R := by
  refine N.linkNetwork_legal P R _ _ mark (fun v => ?_) (fun μ => ?_) (fun a => ?_)
  · have filt : ∀ g : N.H → ℕ,
        (∑ h : N.H, if halfDst (M := N.M) N.old h = .inr (.inl v) then g h else 0) =
          ∑ h ∈ Finset.univ.filter (fun h => N.halfEnd h = .inr v), g h := by
      intro g
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun h _ => if_congr (N.halfDst_eq_old h v) rfl rfl
    rw [filt]
    refine mod_eq_zero_of_gcd_casts hco hright ?_ ?_
    · push_cast [crtExp_left_dvd hco (Nat.gcd_dvd_left o R.rightOrder)]
      exact hσold v
    · push_cast [crtExp_right, ZMod.natCast_zmod_val]
      exact hfold v
  · rw [N.linkNetwork_degree_mid]
    refine (mod_eq_of_gcd_casts hco hleft ?_ ?_).symm
    · push_cast [crtExp_left_dvd hco (Nat.gcd_dvd_left o R.leftOrder)]
      rw [hσmid]
      ring
    · push_cast [crtExp_right, ZMod.natCast_zmod_val]
      rw [hfmid, Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]
      ring
  · refine mod_eq_zero_of_casts hco hright ?_ ?_
    · push_cast [crtExp_left]
      ring
    · push_cast [crtExp_right]
      rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self]
      ring

end FieldNetwork

end SymPlGH.Structure.Primary
