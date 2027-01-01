module

public import SymPlGH.Bridge.Map.MapPrimalFrontRowSource
public import SymPlGH.Bridge.Map.MapCanonicalVertexNumbering

/-!
# Numbering physical local prefix sites

The source-paid site printer emits every physical front-row slot once.
Its list position is therefore a finite variable ID. The comparison to
typed sites uses the physical row theorem and does not identify the two
enumeration orders.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The source-paid list of numeric physical prefix sites. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalPrefixSites :
    List (ℕ × ℕ) :=
  numericPhysicalPrefixSitesProgram.run
    (((code.pairingIdentifiers,
        certificate.primalSelectedDartIdentifiers),
      certificate.primal.root.val.val),
      numericSuccessorTable code.rotation)

/-- Every printed local site has a distinct numeric pair. -/
theorem MapTreeCotreeCertificate.primalPhysicalPrefixSites_nodup :
    certificate.primalPhysicalPrefixSites.Nodup := by
  unfold MapTreeCotreeCertificate.primalPhysicalPrefixSites
  rw [numericPhysicalPrefixSitesProgram_run]
  apply List.nodup_flatMap.mpr
  constructor
  · intro number _
    rw [numericPhysicalPrefixSitesAtVertexProgram_run,
      List.mapIdx_eq_ofFn]
    apply List.nodup_ofFn_ofInjective
    intro first second heq
    apply Fin.ext
    have hcount : first.val + 1 = second.val + 1 := by
      simpa using congrArg Prod.snd heq
    omega
  · apply (numericVertexRepresentatives_nodup code).pairwise_of_forall_ne
    intro first _ second _ hne
    apply List.disjoint_left.mpr
    intro site hfirst hsecond
    simp only [numericPhysicalPrefixSitesAtVertexProgram_run,
      List.mapIdx_eq_ofFn] at hfirst hsecond
    obtain ⟨firstSlot, hfirstSlot⟩ := List.mem_ofFn.mp hfirst
    obtain ⟨secondSlot, hsecondSlot⟩ := List.mem_ofFn.mp hsecond
    have hfst := congrArg Prod.fst (hfirstSlot.trans hsecondSlot.symm)
    exact hne hfst

/-- A source list position is equivalent to a numeric site printed by
the standard-TM2 source program. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalPrefixSiteEquiv :
    Fin certificate.primalPhysicalPrefixSites.length ≃
      {site : ℕ × ℕ // site ∈ certificate.primalPhysicalPrefixSites} :=
  certificate.primalPhysicalPrefixSites_nodup.getEquiv _

/-- Typed physical sites and printed numeric sites are the same finite
carrier, with no assumption on the order of either list. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalPrefixSiteNumericEquiv :
    {site : NumericMapVertex code × ℕ //
      site ∈ certificate.primalLocalPrefixSites} ≃
    {site : ℕ × ℕ //
      site ∈ certificate.primalPhysicalPrefixSites} :=
  Equiv.ofBijective
    (fun site =>
      ⟨(site.1.1.val.val, site.1.2),
        (certificate.primalLocalPrefixSites_program_iff _ _).mpr
          ⟨site.1.1, rfl, site.2⟩⟩)
    (by
      constructor
      · intro first second heq
        have hp :
            (first.1.1.val.val, first.1.2) =
              (second.1.1.val.val, second.1.2) :=
          congrArg (fun site : {site : ℕ × ℕ //
            site ∈ certificate.primalPhysicalPrefixSites} => site.1) heq
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply Fin.ext
          exact congrArg Prod.fst hp
        · exact congrArg (fun pair : ℕ × ℕ => pair.2) hp
      · intro site
        obtain ⟨vertex, hnumber, hsite⟩ :=
          (certificate.primalLocalPrefixSites_program_iff
            site.1.1 site.1.2).mp site.2
        refine ⟨⟨(vertex, site.1.2), hsite⟩, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · exact hnumber
        · rfl)

/-- Each output position of the source program names one typed
physical local prefix site, and every such site has one position. -/
noncomputable def MapTreeCotreeCertificate.primalPhysicalPrefixSiteTypedEquiv :
    Fin certificate.primalPhysicalPrefixSites.length ≃
      {site : NumericMapVertex code × ℕ //
        site ∈ certificate.primalLocalPrefixSites} :=
  certificate.primalPhysicalPrefixSiteEquiv.trans
    certificate.primalPhysicalPrefixSiteNumericEquiv.symm

end SymPlGH.Bridge
