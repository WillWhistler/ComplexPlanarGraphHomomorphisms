module

public import SymPlGH.Paper.SharpCounts.Code
public import SymPlGH.Paper.SharpCertificate.Final
public import SymPlGH.Paper.SharpCounts.Witness

/-!
# Theorem 42.2: an exact certificate of the even case, with its itemised bounds

There is a finite list of shapes of certificates of the even case, computed from a code of a bipartite twinned
Hadamard matrix of the even case (`evenListItemised`, computable by `evenListItemised_computable`), such that every
shape of the list has the itemised bounds of Theorem 42.2 (`Itemised`: at most `3^(φ(ℓ) n^16)` displacement wires on
each side, a number whose square is `n_dis` (`sideOf_sq`); at most `2(ℓ + n_wt + 2 n_dis)` wire types, each of
dimension at most `n'^ℓ`; at most `n_wt + 2 n_dis + 2` listed readouts, each on a string of at most one wire type; at
most `n_sum` summands, each of dimension at most `n_sum`; strings `Z_i` of length at most `n_sum`; expansions with at
most `dim(Z_i X Z_{i'}^∨)` terms), and, if the matrix has finite type, some valid shape of the list has a true sentence
(`sortedEvenCoveredItemised`). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound SymPlGH.Assembly SymPlGH.Decision.Bounded
open SymPlGH.Decision.RealTest (envOf)

/-- **The certificate of Theorem 42.2 with its itemised bounds**: at a code of the sorted even branch denoting a
sheet of finite raw type, a candidate of Lemma 45.1 passing the full check has a cyclic datum and parts of code at
most `evenBoundSharp c` with the itemised bounds that pass the even checks with a true augmented sentence. -/
theorem sortedEven_cert_itemised :
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = Compile.Bal.Branch.sortedEven →
      Denotes c S → S.IsSheet → S.FRT → Described c S L →
        ∃ (D : EvenParts) (w : PrimCert) (d : CycCode), Encodable.encode D ≤ evenBoundSharp c ∧ w ∈ primCands c ∧
          primaryCertFull c w = true ∧ cycOf c w = some d ∧ Itemised D w ∧
          evenValid moreQ c (some d) (D.shape moreQ c (some d)) = true ∧
          ((evenAug (D.shape moreQ c (some d)) (layOf (D.shape moreQ c (some d)))).compileV []).Holds
            (SymPlGH.Decision.RealTest.envOf L) := by
  intro c S L hb hd hS hf _
  cases S with
  | ordinary P =>
    exfalso
    have h1 := hd.1
    have h2 := ordinary_false_of_isSortedB (sorted_of_branch (.inr hb))
    simp [EdgeProblem.isOrdinary] at h1
    rw [h1] at h2
    exact Bool.noConfusion h2
  | sorted F B =>
    obtain ⟨w, hw, hp, hmom, hlaws⟩ := canonicalCyclic_hasFiniteRawType_exact hd hS hf (sorted_of_branch (.inr hb))
    have hp1 : primaryCert c w = true := by
      simp only [primaryCertFull, Bool.and_eq_true] at hp
      exact hp.1
    obtain ⟨h, hbf⟩ := primaryCert_data hd hS hp1
    have hm := certMatches_buildData hd hS hp h hbf
    obtain ⟨Fr, FO, hFN, FC, hNU, hB, hV, hval, -⟩ :=
      exists_frame_of_primary_counts grade_one_junctions closingPadsDrop c hm hmom (primaryCert_twoPow hp1)
        (hlaws h hbf).2
    have hbound : Encodable.encode Fr.parts ≤ evenBoundSharp c := encode_parts_le_evenBoundSharp hw rfl FO hFN FC
    refine ⟨Fr.parts, w, cycData w.couponExponent w.period w.t w.n w.cExp w.moments, hbound, hw, hp, rfl,
      itemised_parts (primaryCert_twoPow hp1).1 hFN FC hNU hB hV, (hval L).1, ?_⟩
    with_reducible exact (hval L).2

/-- **The listed certificates of Theorem 42.2**: the certificates of all parts of code at most `evenBoundSharp c`
at all candidates of Lemma 45.1 that have the itemised bounds. -/
def evenListItemised (c : SheetCode) : List (Shape × PrimCert) :=
  (partsUpTo (evenBoundSharp c)).flatMap fun D =>
    (primCands c).flatMap fun w => cond (itemisedB c D w) [shapeCert c D w] []

theorem evenListItemised_computable : Computable evenListItemised := by
  have hg : Computable₂ fun (p : SheetCode × EvenParts) (w : PrimCert) =>
      cond (itemisedB p.1 p.2 w) [shapeCert p.1 p.2 w] [] := by
    have he : Primrec fun q : (SheetCode × EvenParts) × PrimCert => (q.1.1, q.1.2, q.2) :=
      Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
    have hi : Computable fun q : (SheetCode × EvenParts) × PrimCert => itemisedB q.1.1 q.1.2 q.2 :=
      (itemisedB_primrec.comp he).to_comp
    have hs : Computable fun q : (SheetCode × EvenParts) × PrimCert => shapeCert q.1.1 q.1.2 q.2 :=
      Computable.comp (f := fun p : SheetCode × EvenParts × PrimCert => shapeCert p.1 p.2.1 p.2.2)
        (g := fun q : (SheetCode × EvenParts) × PrimCert => (q.1.1, q.1.2, q.2)) shapeCert_computable he.to_comp
    exact (Computable.cond hi (Computable.list_cons.comp hs (Computable.const [])) (Computable.const [])).to₂
  have hin : Computable₂ fun (c : SheetCode) (D : EvenParts) =>
      (primCands c).flatMap fun w => cond (itemisedB c D w) [shapeCert c D w] [] :=
    (computable_list_flatMap (f := fun p : SheetCode × EvenParts => primCands p.1)
      (g := fun p w => cond (itemisedB p.1 p.2 w) [shapeCert p.1 p.2 w] [])
      (primCands_computable.comp Computable.fst) hg).to₂
  exact computable_list_flatMap (f := fun c => partsUpTo (evenBoundSharp c))
    (g := fun c D => (primCands c).flatMap fun w => cond (itemisedB c D w) [shapeCert c D w] [])
    (partsUpTo_primrec.to_comp.comp evenBoundSharp_computable) hin

/-- **Every listed shape of Theorem 42.2 has the itemised bounds.** -/
theorem evenListItemised_itemised (c : SheetCode) {x : Shape × PrimCert} (hx : x ∈ evenListItemised c) :
    ∃ (D : EvenParts) (w : PrimCert), x = shapeCert c D w ∧ Itemised D w := by
  obtain ⟨D, -, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨w, -, hx⟩ := List.mem_flatMap.1 hx
  cases hi : itemisedB c D w
  · rw [hi] at hx; cases hx
  · rw [hi] at hx
    exact ⟨D, w, List.mem_singleton.1 hx, (itemisedB_iff c D w).1 hi⟩

/-- **The list of Theorem 42.2 covers the sorted even branch**: at a code of the branch denoting a sheet of finite
type, some listed certificate is valid and has a true sentence. -/
theorem evenListItemised_covered (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .sortedEven)
    (hd : Denotes c S) (hS : S.IsSheet) (hf : S.FRT) (hl : Described c S L) :
    ∃ x ∈ evenListItemised c, (evenSpecQ 0).valid c ((evenSpecQ 0).fill x) = true ∧
      ((evenSpecQ 0).sent c ((evenSpecQ 0).fill x)).Holds (envOf L) := by
  obtain ⟨D, w, d, hD, hw, hp, hcyc, hit, hv, hh⟩ := sortedEven_cert_itemised c S L hb hd hS hf hl
  refine ⟨shapeCert c D w, List.mem_flatMap.2 ⟨D, mem_partsUpTo hD, List.mem_flatMap.2 ⟨w, hw, ?_⟩⟩, ?_, ?_⟩
  · rw [(itemisedB_iff c D w).2 hit]
    exact List.mem_singleton_self _
  · show (primaryCertFull c w && evenValid moreQ c (cycOf c w) (D.shape moreQ c (cycOf c w))) = true
    rw [hp, hcyc, hv]
    rfl
  · show ((evenAug (D.shape moreQ c (cycOf c w)) (layOf (D.shape moreQ c (cycOf c w)))).compileV []).Holds
      (envOf L)
    rw [hcyc]
    exact hh

/-- **Theorem 42.2: an exact certificate, even case.** There is a finite list of shapes of certificates of the even
case, computed from a code (`Computable`), such that every listed shape is the shape of parts with the itemised
bounds of Theorem 42.2 (`Itemised`), and, at every code of the sorted even branch denoting a sheet of finite type,
some valid shape of the list has a true sentence. -/
theorem sortedEvenCoveredItemised :
    ∃ xs : SheetCode → List (evenSpecQ 0).cert.denote, Computable xs ∧
      (∀ c, ∀ x ∈ xs c, ∃ (D : EvenParts) (w : PrimCert), x = shapeCert c D w ∧ Itemised D w) ∧
      Covered (fun _ => evenSpecQ 0) (fun _ => xs) .sortedEven :=
  ⟨evenListItemised, evenListItemised_computable, fun c _ hx => evenListItemised_itemised c hx,
    fun c S L hb hd hs hf hl => evenListItemised_covered c S L hb hd hs hf hl⟩

end SymPlGH.Decision.Even.Exist
