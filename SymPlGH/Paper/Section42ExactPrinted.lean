module

public import SymPlGH.Paper.Section42ExactPaper

/-!
# Theorem 42.2 as printed: the list, its bounds and the exact certificate

* `sideOf_eq_totient`: the bound `sideOf w` of the displacement wires of one side is `3^(φ(ℓ) n^16)`, `ℓ = 2^t`.
* `evenListItemised_displacement`: every shape of the list of Theorem 42.2 has the itemised bounds, and at most
  `3^(φ(ℓ) n^16)` displacement wires on each side.
* `theorem_42_2_printed`: **Theorem 42.2**: there is a finite list of shapes of certificates of the even case,
  computed from a code, whose shapes have at most `3^(φ(ℓ) n^16)` displacement wires on each side and the other
  itemised bounds, such that, if the matrix has finite type, some valid shape of the list has a true sentence; and
  matrices make the sentence of a valid shape of the list true whose certified space is equal to the span of the
  powers `pw(f)` of the values `f` of the connected gadgets of `𝒲` with two distinct left terminals whose degrees are
  multiples of `ℓ`: the certificate is exact.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Decision.Even.Exist
open SymPlGH.Decision.Bounded SymPlGH.Assembly SymPlGH.Decision.Even.Cert
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug Key fillA)

/-- **The bound of the displacement wires of one side is `3^(φ(ℓ) n^16)`**, `ℓ = 2^t`. -/
theorem sideOf_eq_totient (w : PrimCert) : sideOf w = 3 ^ (Nat.totient (2 ^ w.t) * w.n ^ 16) := by
  rcases Nat.eq_zero_or_pos w.t with h | h
  · rw [sideOf, h, Bound.qOf]
    simp only [Nat.zero_sub, pow_zero, Nat.totient_one, one_mul]
    ring_nf
  · exact sideOf_eq h

/-- The number of displacement wires of the side `s` of parts `D`. -/
theorem itemised_displacement {D : EvenParts} {w : PrimCert} (h : Itemised D w) (s : Bool) :
    (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤
      3 ^ (Nat.totient (2 ^ w.t) * w.n ^ 16) :=
  sideOf_eq_totient w ▸ h.1 s

/-- **Every shape of the list of Theorem 42.2 has the itemised bounds, with at most `3^(φ(ℓ) n^16)` displacement
wires on each side.** -/
theorem evenListItemised_displacement (c : SheetCode) {x : Shape × PrimCert} (hx : x ∈ evenListItemised c) :
    ∃ (D : EvenParts) (w : PrimCert), x = shapeCert c D w ∧ Itemised D w ∧
      ∀ s : Bool, (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤
        3 ^ (Nat.totient (2 ^ w.t) * w.n ^ 16) := by
  obtain ⟨D, w, rfl, h⟩ := evenListItemised_itemised c hx
  exact ⟨D, w, rfl, h, itemised_displacement h⟩

/-- **Theorem 42.2 (an exact certificate, even case).** There is a finite list of shapes of certificates of the
even case, computed from a code (`Computable`), such that every shape of the list is the shape of parts with the
itemised bounds of Theorem 42.2 (`Itemised`), in particular with at most `3^(φ(ℓ) n^16)` displacement wires on each
side, `ℓ = 2^t`; such that, at every code of the sorted even branch denoting a sheet of finite type, some valid shape
of the list has a true sentence; and such that, at such a code, the list contains the shape of parts `D` at a
candidate `w` of Lemma 45.1(b) that passes its check and describes the candidate data `P`, with at most
`3^(φ(ℓ) n^16)` displacement wires on each side (`ℓ = 2^t` and `n` of `P`), which is valid, and matrices make its
sentence true whose certified space is equal to the span of the powers `pw(f)` of the values `f` of the connected
gadgets of `𝒲` with two distinct left terminals whose degrees are multiples of `ℓ`: the certificate is exact. -/
theorem theorem_42_2_printed :
    ∃ xs : SheetCode → List (evenSpecQ 0).cert.denote, Computable xs ∧
      (∀ c, ∀ x ∈ xs c, ∃ (D : EvenParts) (w : PrimCert), x = shapeCert c D w ∧ Itemised D w ∧
        ∀ s : Bool, (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤
          3 ^ (Nat.totient (2 ^ w.t) * w.n ^ 16)) ∧
      Covered (fun _ => evenSpecQ 0) (fun _ => xs) .sortedEven ∧
      ∀ {c : SheetCode} {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} (L : List ℝ),
        branchOf c = Compile.Bal.Branch.sortedEven → Denotes c (.sorted F B) →
        (EdgeProblem.sorted F B).IsSheet → (EdgeProblem.sorted F B).FRT →
      ∃ (D : EvenParts) (w : PrimCert) (d : CycCode) (P : Branch.PrimaryData F B), CertMatches w P ∧
        shapeCert c D w ∈ xs c ∧
        (∀ s : Bool, (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤
          3 ^ (Nat.totient (2 ^ P.t) * P.n ^ 16)) ∧
        Encodable.encode D ≤ Bound.evenBoundSharp c ∧ w ∈ primCands c ∧ primaryCertFull c w = true ∧
        cycOf c w = some d ∧ Itemised D w ∧
        Cert.evenValid Cert.moreQ c (some d) (D.shape Cert.moreQ c (some d)) = true ∧
        ∃ (lay : EvenLayout) (_ : Cert.layOf (D.shape Cert.moreQ c (some d)) = lay) (hn : P.n = lay.q)
          (sz : ELtr → ℕ) (N : NClass sz) (nN : ℕ) (A : ℕ → FM)
          (hI : IntervalLaws (D.shape Cert.moreQ c (some d)) lay A N nN) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ)
          (_ : (evenAug (D.shape Cert.moreQ c (some d)) lay).Lits L
            (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
          (_ : (evenAug (D.shape Cert.moreQ c (some d)) lay).Extra (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
          (ha : (evenAug (D.shape Cert.moreQ c (some d)) lay).ActionChecks
            (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
          (hs : ScalarRef (evenAug (D.shape Cert.moreQ c (some d)) lay)
            (fillA (D.shape Cert.moreQ c (some d)) lay A v a))
          (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt),
          (Shape.slotModel ha).slotDt.Matches ∧
          ((evenAug (D.shape Cert.moreQ c (some d)) (Cert.layOf (D.shape Cert.moreQ c (some d)))).compileV []).Holds
            (SymPlGH.Decision.RealTest.envOf L) ∧
          Cert.slotCertifiedSpace ha hs hI.ok hI.replica hl =
            Cert.paperPowerSpan (Cert.cycAt P hn).2.2.2 (Cert.cycAt P hn).2.2.2.field.complexEmbedding (2 ^ P.t) := by
  refine ⟨evenListItemised, evenListItemised_computable, fun c _ hx => evenListItemised_displacement c hx,
    fun c S L hb hd hs hf hl => evenListItemised_covered c S L hb hd hs hf hl, ?_⟩
  intro c l r F B L hb hd hS hf
  obtain ⟨D, w, d, P, hm, h1, h2, h3, h4, h5, rest⟩ := sortedEven_cert_exact_paper L hb hd hS hf
  have hmem : shapeCert c D w ∈ evenListItemised c := by
    refine List.mem_flatMap.2 ⟨D, mem_partsUpTo h1, List.mem_flatMap.2 ⟨w, h2, ?_⟩⟩
    rw [(itemisedB_iff c D w).2 h5]
    exact List.mem_singleton_self _
  have hdisp : ∀ s : Bool, (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤
      3 ^ (Nat.totient (2 ^ P.t) * P.n ^ 16) := by
    rw [hm.2.2.1, hm.2.2.2.1]
    exact itemised_displacement h5
  exact ⟨D, w, d, P, hm, hmem, hdisp, h1, h2, h3, h4, h5, rest⟩

end SymPlGH.Decision.Even.Open
