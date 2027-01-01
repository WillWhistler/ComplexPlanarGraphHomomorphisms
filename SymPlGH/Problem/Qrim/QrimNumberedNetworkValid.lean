module

public import SymPlGH.Problem.Qrim.QrimNumberedNetwork

/-!
# Validate all numeric rows of the emitted paid Q-rim query

The only old-site premise is the original bound of a printed column
contact. Every introduced vertex and coupon pin is accounted for by
the same actual private-site or active-return list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open SymPlGH.Complexity.Structured
open scoped Classical

variable (rows : List (ℕ × List QrimContact))

private theorem privateSite_mem (row : ℕ × List QrimContact) (present : row ∈ rows)
    (p : QrimContact) (atRow : p ∈ row.2) (coupon upper : Bool)
    (needed : coupon = true → p.2.1 = false) :
    (coupon,p.1,upper) ∈ (numberedQrimVerticesProgram.run rows).2 := by
  rw [numberedQrimVerticesProgram_columns]
  refine List.mem_flatMap.mpr ⟨row,present,?_⟩
  rw [numberedQrimWireSitesProgram_run]
  refine List.mem_filterMap.mpr ⟨.inr (coupon,p.1,upper),List.mem_flatMap.mpr ⟨p,atRow,?_⟩,rfl⟩
  change Sum.inr (coupon,p.1,upper) ∈
    (.inr (false,p.1,!decide (p.1 % 2 = 1)) ::
      (if p.2.1 then [.inl p.2.2] else
        [.inr (true,p.1,!decide (p.1 % 2 = 1)),.inr (true,p.1,decide (p.1 % 2 = 1))]) ++
      [.inr (false,p.1,decide (p.1 % 2 = 1))])
  cases coupon <;> cases side : p.2.1 <;> cases upper <;> by_cases d : p.1 % 2 = 1 <;> simp_all

private theorem qrimNumberedLaneOccurrences_valid (paidQ n : ℕ)
    (oldSite : ∀ row ∈ rows, ∀ p ∈ row.2, p.2.1 = true → p.2.2 < n)
    (e : QrimBinaryOccurrence)
    (present : e ∈ (qrimNumberedLaneOccurrencesProgram paidQ).run
      ((n,(numberedQrimVerticesProgram.run rows).2),rows)) :
    e.1 < n + (numberedQrimVerticesProgram.run rows).2.length ∧
      e.2.1 < n + (numberedQrimVerticesProgram.run rows).2.length ∧ e.2.2 = paidQ := by
  let names := (numberedQrimVerticesProgram.run rows).2
  rw [qrimNumberedLaneOccurrencesProgram_run] at present
  obtain ⟨edge,fromRow,rfl⟩ := List.mem_map.mp present
  obtain ⟨row,printed,seen⟩ := List.mem_flatMap.mp fromRow
  have pin (p : QrimContact) (visible : p ∈ row.2) (coupon upper : Bool)
      (need : coupon = true → p.2.1 = false) :
      qrimColumnAddress (n,names) (.inr (coupon,p.1,upper)) < n + names.length := by
    rw [← qrimColumnAddressProgram_run]
    exact (qrimColumnAddress_private_range (n,names) (coupon,p.1,upper)
      (privateSite_mem rows row printed p visible coupon upper need)).2
  rcases List.mem_append.mp seen with gap | flank
  · rw [numberedQrimLaneEdgesProgram_run,numberedQrimGapsProgram_run,List.map_map] at gap
    obtain ⟨⟨a,b⟩,pair,rfl⟩ := List.mem_map.mp gap
    have endpoints := List.of_mem_zip pair
    have inRows : b ∈ row.2 := (List.mem_append.mp endpoints.2).elim
      (fun yes => List.mem_of_mem_drop yes) (fun yes => List.mem_of_mem_take yes)
    exact ⟨pin a endpoints.1 false _ (fun bad => (Bool.false_ne_true bad).elim),
      pin b inRows false _ (fun bad => (Bool.false_ne_true bad).elim),rfl⟩
  · rw [numberedQrimLaneEdgesProgram_run] at flank
    obtain ⟨pair,pairAt,edgeAt⟩ := List.mem_flatMap.mp flank
    obtain ⟨p,visible,rfl⟩ := List.mem_map.mp pairAt
    have stable (upper : Bool) :
        qrimColumnAddress (n,names)
          (if p.2.1 then .inl p.2.2 else .inr (true,p.1,upper)) < n + names.length := by
      cases coast : p.2.1
      · exact pin p visible true upper (fun _ => coast)
      · exact (oldSite row printed p visible coast).trans_le (Nat.le_add_right _ _)
    rcases List.mem_cons.mp edgeAt with rfl | tail
    · exact ⟨pin p visible false false (fun bad => (Bool.false_ne_true bad).elim),stable false,rfl⟩
    · rw [List.mem_singleton] at tail
      rw [tail]
      exact ⟨pin p visible false true (fun bad => (Bool.false_ne_true bad).elim),stable true,rfl⟩

private theorem qrimNumberedCrossingPorts_bound
    (n dart : ℕ) (printed : dart ∈ (numberedQrimVerticesProgram.run rows).1.1)
    (port : ℕ) (present : port ∈ qrimNumberedCrossingPortsProgram.run
      (qrimCouponLayoutProgram.run (n,numberedQrimVerticesProgram.run rows),dart)) :
    port < n + (numberedQrimVerticesProgram.run rows).2.length +
       4 * (numberedQrimVerticesProgram.run rows).1.2.length := by
  let issued := numberedQrimVerticesProgram.run rows
  let names := issued.2
  let cut := (n + names.length,issued.1.2)
  have active : dart/2 ∈ issued.1.2 :=
    ((numberedQrimVerticesProgram_edges rows).2 (dart/2)).mpr ⟨dart,printed,rfl⟩
  have source := printed
  rw [numberedQrimVerticesProgram_darts] at source
  obtain ⟨row,here,on_row⟩ := List.mem_flatMap.mp source
  obtain ⟨p,presentP,same⟩ := List.mem_map.mp on_row
  obtain ⟨seen,pay⟩ := List.mem_filter.mp presentP
  have isReturn : p.2.1 = false :=
    Bool.eq_false_of_not_eq_true (fun yes => Bool.false_ne_true ((congrArg Bool.not yes).symm.trans pay))
  have forQ (upper : Bool) :
      qrimColumnAddress (n,names) (.inr (true,dart,upper)) < n + names.length := by
    rw [← qrimColumnAddressProgram_run,← same]
    exact (qrimColumnAddress_private_range (n,names) (true,p.1,upper)
      (privateSite_mem rows row here p seen true upper (fun _ => isReturn))).2
  have forR (slot : ℕ) (fits : slot < 4) :
      qrimNumberedRowCut cut (dart/2) slot < n + names.length + 4 * issued.1.2.length := by
    rw [← qrimNumberedRowCutProgram_run]
    exact (qrimNumberedRowCut_range cut (dart/2) slot active fits).2
  rw [qrimNumberedCrossingPortsProgram_run,qrimCouponLayoutProgram_run] at present
  change port ∈ [qrimColumnAddress (n,names) (.inr (true,dart,false)),
    qrimNumberedRowCut cut (dart/2) (if dart%2 = 1 then 1 else 3),
    qrimColumnAddress (n,names) (.inr (true,dart,true)),
    qrimNumberedRowCut cut (dart/2) (if dart%2 = 1 then 0 else 2)] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact (forQ false).trans_le (Nat.le_add_right _ _)
  · exact forR _ (by split <;> decide)
  · exact (forQ true).trans_le (Nat.le_add_right _ _)
  · exact forR _ (by split <;> decide)

attribute [local irreducible] numberedQrimNetworkProgram numberedQrimVerticesProgram in
/-- The actual base and each fixed-template attachment have the
written bounds. This applies before using any field evaluation. -/
theorem numberedQrimNetworkProgram_valid {b : ℕ} (g : MixedCode) (domains : ℕ)
    (valid : g.Valid b (domains+2))
    (oldSite : ∀ row ∈ rows, ∀ p ∈ row.2, p.2.1 = true → p.2.2 < g.vertices)
    (cross maskP maskQ paidP : Fin b) (tag : Fin 2) (h : ℕ) :
    ((numberedQrimNetworkProgram paidP.val maskQ.val tag domains).run (g,rows)).Valid
      [qrimCrossingTemplate cross maskP maskQ tag h domains] b (domains+2) := by
  rw [numberedQrimNetworkProgram_run]
  let issued := numberedQrimVerticesProgram.run rows
  let names := issued.2
  let cuts := (g.vertices + names.length,issued.1.2)
  let n := g.vertices+names.length+4*issued.1.2.length
  let T := qrimCrossingTemplate cross maskP maskQ tag h domains
  constructor
  · constructor
    · intro e present
      rcases List.mem_append.mp present with old | lane
      · rw [qrimClippedOccurrencesProgram_run] at old
        obtain ⟨piece,atPieces,there⟩ := List.mem_flatten.mp old
        obtain ⟨i,onEdges,looks⟩ := List.mem_mapIdx.mp atPieces
        rw [← looks,qrimClippedOccurrenceProgram_run,qrimCouponLayoutProgram_run] at there
        have oldFits := valid.1 _ (List.getElem_mem onEdges)
        change e ∈ (if i ∈ cuts.2 then
            [(g.edges[i].1,qrimNumberedRowCut cuts i 0,paidP.val),
             (qrimNumberedRowCut cuts i 1,qrimNumberedRowCut cuts i 2,g.edges[i].2.2),
             (qrimNumberedRowCut cuts i 3,g.edges[i].2.1,paidP.val)]
          else [g.edges[i]]) at there
        have grow : g.vertices ≤ n := by dsimp only [n]; omega
        have hit (slot : Fin 4) (active : i ∈ cuts.2) :
            qrimNumberedRowCut cuts i slot.val < n := by
          rw [← qrimNumberedRowCutProgram_run]
          exact (qrimNumberedRowCut_range cuts i slot.val active slot.isLt).2
        by_cases active : i ∈ cuts.2
        · rw [ite_eq_left active] at there
          simp only [List.mem_cons,List.not_mem_nil,or_false] at there
          rcases there with rfl | rfl | rfl
          · exact ⟨oldFits.1.trans_le grow,hit 0 active,paidP.isLt⟩
          · exact ⟨hit 1 active,hit 2 active,oldFits.2.2⟩
          · exact ⟨hit 3 active,oldFits.2.1.trans_le grow,paidP.isLt⟩
        · rw [ite_eq_right active,List.mem_singleton] at there
          subst e
          exact ⟨oldFits.1.trans_le grow,oldFits.2.1.trans_le grow,oldFits.2.2⟩
      · rw [qrimCouponLayoutProgram_run] at lane
        have fits := qrimNumberedLaneOccurrences_valid rows maskQ.val g.vertices oldSite e lane
        exact ⟨fits.1.trans_le (Nat.le_add_right _ _),fits.2.1.trans_le (Nat.le_add_right _ _),
          fits.2.2.symm ▸ maskQ.isLt⟩
    · intro u present
      rcases List.mem_append.mp present with old | new
      · have fits := valid.2 u old
        exact ⟨fits.1.trans_le (by dsimp only [n]; omega),fits.2⟩
      · rcases List.mem_append.mp new with col | row
        · obtain ⟨i,read,rfl⟩ := List.mem_map.mp col
          have fits := List.mem_range.mp read
          exact ⟨by dsimp only [n,names]; omega,Nat.add_lt_add_left (1-tag).isLt _⟩
        · obtain ⟨i,read,rfl⟩ := List.mem_map.mp row
          have fits := List.mem_range.mp read
          exact ⟨by dsimp only [n,names]; omega,Nat.add_lt_add_left tag.isLt _⟩
  · constructor
    · intro t one
      have same : t = T := List.mem_singleton.mp one
      subst t
      exact (qrimCrossingTemplate_typed (fun (_ : Fin b) _ _ => True)
        cross maskP maskQ tag h domains trivial trivial trivial).valid
    · intro gate live
      obtain ⟨ports,printed,rfl⟩ := List.mem_map.mp live
      rw [qrimNumberedCrossingRosterProgram_run] at printed
      obtain ⟨dart,visible,rfl⟩ := List.mem_map.mp printed
      refine ⟨?_,?_,fun v present => qrimNumberedCrossingPorts_bound rows g.vertices dart visible v present⟩
      · change 0 < (1 : ℕ)
        decide
      · rw [qrimNumberedCrossingPortsProgram_run]
        rfl

end SymPlGH.TwoSorted
