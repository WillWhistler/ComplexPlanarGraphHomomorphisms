module

public import SymPlGH.Even.Direct.White.WhiteBigonChordRun
public import SymPlGH.Even.Direct.ShapeCounts

/-!
# The names of the segment of a white bigon read as one chord

Theorem 14.10 and Lemma 14.23. The corners of the segment carry new names
`chordFresh base k s`, the index `k` running along the segment (`chordTerms_mem`, `fringeTerms_mem`), and old names:
the leg and host ribbon of the corner of a dart, the chain end and host ribbon of a fringe leaf. The old names lie in
the slots of the darts of the segment (`shapePiece`), which are pairwise distinct in a written state
(`shape_separation`), so all the names of the segment are distinct (`chordTerms_names_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ)

/-- A fringe term comes from a fringe leaf at an index in range. -/
theorem fringeTerms_mem : ∀ (j : ℕ) (fs : List FringeLeaf), ∀ t ∈ fringeTerms base j fs,
    ∃ f ∈ fs, ∃ k, j ≤ k ∧ k < j + fs.length ∧ t = fringeTerm base k f
  | _, [], t, ht => absurd ht (by simp [fringeTerms])
  | j, f :: fs, t, ht => by
      simp only [fringeTerms,List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨f,List.mem_cons_self,j,le_rfl,by simp,rfl⟩
      · obtain ⟨f',hf',k,hk₁,hk₂,rfl⟩ := fringeTerms_mem (j+1) fs t ht
        exact ⟨f',List.mem_cons_of_mem _ hf',k,by omega,by simp; omega,rfl⟩

/-- Every corner of the segment is the corner of a dart of the run or of one of its fringe leaves, with an index at
least the first index. -/
theorem chordTerms_mem : ∀ (j : ℕ) (run : List ℕ), ∀ t ∈ chordTerms M fringe base j run,
    (∃ o ∈ run, ∃ k, j ≤ k ∧ t = liveTerm M base k o) ∨
      ∃ o ∈ run, ∃ f ∈ fringe o, ∃ k, j ≤ k ∧ t = fringeTerm base k f
  | _, [], t, ht => absurd ht (by simp [chordTerms])
  | j, o :: run, t, ht => by
      simp only [chordTerms,List.mem_cons,List.mem_append] at ht
      rcases ht with rfl | ht | ht
      · exact Or.inl ⟨o,List.mem_cons_self,j,le_rfl,rfl⟩
      · obtain ⟨f,hf,k,hk,-,rfl⟩ := fringeTerms_mem base (j+1) (fringe o) t ht
        exact Or.inr ⟨o,List.mem_cons_self,f,hf,k,by omega,rfl⟩
      · rcases chordTerms_mem (j + 1 + (fringe o).length) run t ht with ⟨o',ho',k,hk,rfl⟩ | ⟨o',ho',f,hf,k,hk,rfl⟩
        · exact Or.inl ⟨o',List.mem_cons_of_mem _ ho',k,by omega,rfl⟩
        · exact Or.inr ⟨o',List.mem_cons_of_mem _ ho',f,hf,k,by omega,rfl⟩

/-- The new names of the move lie above the base. -/
theorem chordFresh_ge (j s : ℕ) : base + 6 ≤ chordFresh base j s := by unfold chordFresh; omega

/-- Fresh chord names are two modulo three. -/
theorem chordFresh_mod (mod : base % 3 = 2) (j s : ℕ) : chordFresh base j s % 3 = 2 := by unfold chordFresh; omega

/-- The corner of a live dart of the segment carries the new name of its pair. -/
theorem liveTerm_pair (mod : base % 3 = 2) : ∀ (j : ℕ) (run : List ℕ) (k o : ℕ),
    liveTerm M base k o ∈ chordTerms M fringe base j run →
    (legName (M.name o),chordFresh base k 4) ∈ chordLegPairs M fringe base j run
  | _, [], _, _, h => absurd h (by simp [chordTerms])
  | j, o' :: run, k, o, h => by
      simp only [chordTerms,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h
      · have r := congrArg SegTerm.r h
        have l := congrArg SegTerm.ℓ h
        simp only [liveTerm] at r l
        have := (chordFresh_inj (by omega) (by omega) r).1
        subst this
        rw [l]
        exact List.mem_cons_self
      · obtain ⟨f,-,k',-,-,e⟩ := fringeTerms_mem base (j+1) (fringe o') _ h
        have l := congrArg SegTerm.ℓ e
        simp only [liveTerm,fringeTerm] at l
        have := chordFresh_mod base mod k' 0
        rw [← l] at this
        unfold legName at this
        omega
      · exact List.mem_cons_of_mem _ (liveTerm_pair mod _ run k o h)

/-- The new names of a corner of the segment. -/
def SegTerm.freshNames (t : SegTerm) : List ℕ := [t.x,t.yo,t.y]

/-- The names of a corner of the segment that are not ribbons yet: the new leg, the intermediate host ribbon and the
two `Y` ribbons. -/
theorem liveTerm_names (k o : ℕ) :
    (liveTerm M base k o).names = [chordFresh base k 4,legName (M.name o),chordFresh base k 1,chordFresh base k 2,
      chordFresh base k 3,hostName (M.name o)] := rfl

/-- The names of a fringe term are the end of its link chain, the four fresh chord names at `k`,
    and its host output. -/
theorem fringeTerm_names (k : ℕ) (f : FringeLeaf) :
    (fringeTerm base k f).names = [linkEnd f.leg f.links,chordFresh base k 0,chordFresh base k 1,chordFresh base k 2,
      chordFresh base k 3,f.hostOut] := rfl

section Slots

variable {root : ℕ → ℕ} {stem : ℕ → List StripLink}
variable (nd : ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup)
variable (below : ∀ o ∈ M.blackDarts, ∀ k < 3, ∀ e ∈ shapePiece M root stem fringe (k,o), e < base)

include nd in
/-- Slot names of two darts, or of two slots of one dart, differ. -/
theorem slot_ne {o o' : ℕ} (ho : o ∈ M.blackDarts) (ho' : o' ∈ M.blackDarts) {k k' : ℕ} (hk : k < 3) (hk' : k' < 3)
    (ne : (k,o) ≠ (k',o')) {e : ℕ} (he : e ∈ shapePiece M root stem fringe (k,o))
    (he' : e ∈ shapePiece M root stem fringe (k',o')) : False :=
  slot_apart (shapePiece M root stem fringe) (shapeSlots M) nd (mem_shapeSlots M k o hk ho)
    (mem_shapeSlots M k' o' hk' ho') ne he he'

include nd in
/-- A shape piece of a black dart has no repeats. -/
theorem slot_nodup {o : ℕ} (ho : o ∈ M.blackDarts) {k : ℕ} (hk : k < 3) :
    (shapePiece M root stem fringe (k,o)).Nodup :=
  (List.nodup_flatMap.mp nd).1 _ (mem_shapeSlots M k o hk ho)

/-- The leg name of a black dart is in its third shape piece. -/
theorem legName_slot (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i)) {o : ℕ}
    (ho : o ∈ M.blackDarts) : legName (M.name o) ∈ shapePiece M root stem fringe (0,o) := by
  rw [← hEnd o ho]; exact ReplayTable.linkEnd_mem _ _

/-- The root of a dart is in its first shape piece. -/
theorem root_slot (o : ℕ) : root o ∈ shapePiece M root stem fringe (0,o) := ReplayTable.head_mem_linkLegs _ _

/-- The host name of a dart is in its second shape piece. -/
theorem hostName_slot (o : ℕ) : hostName (M.name o) ∈ shapePiece M root stem fringe (1,o) := List.mem_cons_self

/-- The host output of a fringe leaf is in the second shape piece. -/
theorem hostOut_slot {o : ℕ} {f : FringeLeaf} (hf : f ∈ fringe o) :
    f.hostOut ∈ shapePiece M root stem fringe (1,o) := List.mem_cons_of_mem _ (List.mem_map_of_mem hf)

/-- The chain end of a fringe leaf is in the third shape piece. -/
theorem chainEnd_slot {o : ℕ} {f : FringeLeaf} (hf : f ∈ fringe o) :
    linkEnd f.leg f.links ∈ shapePiece M root stem fringe (2,o) :=
  List.mem_flatMap.mpr ⟨f,hf,ReplayTable.linkEnd_mem _ _⟩

end Slots

/-- Two corners of the segment with different indices and disjoint old names have disjoint names. -/
theorem names_disjoint_of {a b : SegTerm} {ka kb : ℕ} (hk : ka ≠ kb) {oa ob : List ℕ}
    (ha : ∀ e ∈ a.names, (∃ s < 5, e = chordFresh base ka s) ∨ (e ∈ oa ∧ e < base))
    (hb : ∀ e ∈ b.names, (∃ s < 5, e = chordFresh base kb s) ∨ (e ∈ ob ∧ e < base))
    (hold : ∀ e ∈ oa, e ∉ ob) : ∀ e ∈ a.names, e ∉ b.names := by
  intro e hea heb
  rcases ha e hea with ⟨s,hs,rfl⟩ | ⟨ea,la⟩ <;> rcases hb _ heb with ⟨s',hs',e'⟩ | ⟨eb,lb⟩
  · exact hk (chordFresh_inj hs hs' e').1
  · have := chordFresh_ge base ka s; omega
  · rw [e'] at la; have := chordFresh_ge base kb s'; omega
  · exact hold e ea eb

/-- The names of a live term are fresh chord names or old names below the base. -/
theorem liveTerm_split (k o : ℕ) (lo : legName (M.name o) < base) (ho : hostName (M.name o) < base) :
    ∀ e ∈ (liveTerm M base k o).names, (∃ s < 5, e = chordFresh base k s) ∨
      (e ∈ [legName (M.name o),hostName (M.name o)] ∧ e < base) := by
  intro e he
  rw [liveTerm_names] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨4,by omega,rfl⟩
  · exact Or.inr ⟨by simp,lo⟩
  · exact Or.inl ⟨1,by omega,rfl⟩
  · exact Or.inl ⟨2,by omega,rfl⟩
  · exact Or.inl ⟨3,by omega,rfl⟩
  · exact Or.inr ⟨by simp,ho⟩

/-- The names of a fringe term are fresh chord names or old names below the base. -/
theorem fringeTerm_split (k : ℕ) (f : FringeLeaf) (le : linkEnd f.leg f.links < base) (lh : f.hostOut < base) :
    ∀ e ∈ (fringeTerm base k f).names, (∃ s < 5, e = chordFresh base k s) ∨
      (e ∈ [linkEnd f.leg f.links,f.hostOut] ∧ e < base) := by
  intro e he
  rw [fringeTerm_names] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨by simp,le⟩
  · exact Or.inl ⟨0,by omega,rfl⟩
  · exact Or.inl ⟨1,by omega,rfl⟩
  · exact Or.inl ⟨2,by omega,rfl⟩
  · exact Or.inl ⟨3,by omega,rfl⟩
  · exact Or.inr ⟨by simp,lh⟩

section Distinct

variable {root : ℕ → ℕ} {stem : ℕ → List StripLink}
variable (nd : ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup)
variable (below : ∀ o ∈ M.blackDarts, ∀ k < 3, ∀ e ∈ shapePiece M root stem fringe (k,o), e < base)
variable (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))

include nd below in
/-- The names of the corners of the fringe leaves of one dart are distinct, corner by corner. -/
theorem fringeTerms_pairwise {o : ℕ} (ho : o ∈ M.blackDarts) : ∀ (j : ℕ) (fs : List FringeLeaf),
    fs.Sublist (fringe o) →
    (fringeTerms base j fs).Pairwise fun a b => ∀ e ∈ a.names, e ∉ b.names
  | _, [], _ => List.Pairwise.nil
  | j, f :: fs, sub => by
      have hf : f ∈ fringe o := sub.subset List.mem_cons_self
      have ih := fringeTerms_pairwise ho (j+1) fs ((List.sublist_cons_self f fs).trans sub)
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_,ih⟩
      obtain ⟨f',hf',k,hk,-,rfl⟩ := fringeTerms_mem base (j+1) fs b hb
      have hf'' : f' ∈ fringe o := sub.subset (List.mem_cons_of_mem _ hf')
      have lo : ∀ g ∈ fringe o, linkEnd g.leg g.links < base ∧ g.hostOut < base := fun g hg =>
        ⟨below o ho 2 (by omega) _ (chainEnd_slot M fringe hg),below o ho 1 (by omega) _ (hostOut_slot M fringe hg)⟩
      refine names_disjoint_of base (by omega) (fringeTerm_split base j f (lo f hf).1 (lo f hf).2)
        (fringeTerm_split base k f' (lo f' hf'').1 (lo f' hf'').2) fun e he he' => ?_
      -- the chain ends and the host ribbons of two different fringe leaves of one dart differ
      have n1 := slot_nodup M fringe nd ho (k := 1) (by omega)
      have n2 := slot_nodup M fringe nd ho (k := 2) (by omega)
      simp only [shapePiece] at n1 n2
      have n1' : ((f :: fs).map FringeLeaf.hostOut).Nodup :=
        ((List.nodup_cons.mp n1).2).sublist (sub.map _)
      have n2' : ((f :: fs).flatMap fun g => linkLegs g.leg g.links).Nodup := n2.sublist (sub.flatMap _)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he he'
      rcases he with rfl | rfl <;> rcases he' with e' | e'
      · -- two chain ends
        rw [List.flatMap_cons] at n2'
        exact (List.nodup_append.mp n2').2.2 _ (ReplayTable.linkEnd_mem _ _) (linkEnd f.leg f.links)
          (List.mem_flatMap.mpr ⟨f',hf',by rw [e']; exact ReplayTable.linkEnd_mem _ _⟩) rfl
      · -- a chain end and a host ribbon
        exact slot_ne M fringe nd ho ho (k := 2) (k' := 1) (by omega) (by omega) (by simp)
          (chainEnd_slot M fringe hf) (e' ▸ hostOut_slot M fringe hf'')
      · exact slot_ne M fringe nd ho ho (k := 1) (k' := 2) (by omega) (by omega) (by simp)
          (hostOut_slot M fringe hf) (e' ▸ chainEnd_slot M fringe hf'')
      · -- two host ribbons
        rw [List.map_cons] at n1'
        exact (List.nodup_cons.mp n1').1 (e' ▸ List.mem_map_of_mem hf')


include nd below hEnd in
/-- **The names of the corners of the segment are distinct, corner by corner** (Section 14): new names by their
index, old names by their slots. -/
theorem chordTerms_pairwise : ∀ (j : ℕ) (run : List ℕ), run.Nodup → (∀ o ∈ run, o ∈ M.blackDarts) →
    (chordTerms M fringe base j run).Pairwise fun a b => ∀ e ∈ a.names, e ∉ b.names
  | _, [], _, _ => List.Pairwise.nil
  | j, o :: run, ndr, hB => by
      have ho : o ∈ M.blackDarts := hB o List.mem_cons_self
      have oRun : o ∉ run := (List.nodup_cons.mp ndr).1
      have lo : legName (M.name o) < base := below o ho 0 (by omega) _ (legName_slot M fringe hEnd ho)
      have hoN : hostName (M.name o) < base := below o ho 1 (by omega) _ (hostName_slot M fringe o)
      have lf : ∀ o' ∈ M.blackDarts, ∀ g ∈ fringe o', linkEnd g.leg g.links < base ∧ g.hostOut < base :=
        fun o' ho' g hg => ⟨below o' ho' 2 (by omega) _ (chainEnd_slot M fringe hg),
          below o' ho' 1 (by omega) _ (hostOut_slot M fringe hg)⟩
      have ih := chordTerms_pairwise (j + 1 + (fringe o).length) run (List.nodup_cons.mp ndr).2
        (fun o' h => hB o' (List.mem_cons_of_mem _ h))
      have fp := fringeTerms_pairwise M fringe base nd below ho (j+1) (fringe o) (List.Sublist.refl _)
      -- the old names of a dart of the run are apart from those of another dart
      have apart : ∀ o' ∈ run, ∀ a ∈ shapePiece M root stem fringe (0,o) ++ shapePiece M root stem fringe (1,o) ++
          shapePiece M root stem fringe (2,o), ∀ b ∈ shapePiece M root stem fringe (0,o') ++
          shapePiece M root stem fringe (1,o') ++ shapePiece M root stem fringe (2,o'), a ≠ b := by
        intro o' ho' a ha b hb e
        subst e
        have ho'B : o' ∈ M.blackDarts := hB o' (List.mem_cons_of_mem _ ho')
        have ne : o ≠ o' := fun h => oRun (h ▸ ho')
        simp only [List.mem_append] at ha hb
        rcases ha with (ha | ha) | ha <;> rcases hb with (hb | hb) | hb
        all_goals exact slot_ne M fringe nd ho ho'B (by omega) (by omega) (by simp [ne]) ha hb
      have oldOf : ∀ t ∈ chordTerms M fringe base (j + 1 + (fringe o).length) run,
          ∃ k, j + 1 + (fringe o).length ≤ k ∧ ∃ o' ∈ run, ∃ ob : List ℕ,
            (∀ e ∈ t.names, (∃ s < 5, e = chordFresh base k s) ∨ (e ∈ ob ∧ e < base)) ∧
            ∀ e ∈ ob, e ∈ shapePiece M root stem fringe (0,o') ++ shapePiece M root stem fringe (1,o') ++
              shapePiece M root stem fringe (2,o') := by
        intro t ht
        rcases chordTerms_mem M fringe base _ run t ht with ⟨o',ho',k,hk,rfl⟩ | ⟨o',ho',f,hf,k,hk,rfl⟩
        · have ho'B := hB o' (List.mem_cons_of_mem _ ho')
          refine ⟨k,hk,o',ho',_,liveTerm_split M base k o'
            (below o' ho'B 0 (by omega) _ (legName_slot M fringe hEnd ho'B))
            (below o' ho'B 1 (by omega) _ (hostName_slot M fringe o')),fun e he => ?_⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (legName_slot M fringe hEnd ho'B))
          · exact List.mem_append_left _ (List.mem_append_right _ (hostName_slot M fringe o'))
        · have ho'B := hB o' (List.mem_cons_of_mem _ ho')
          refine ⟨k,hk,o',ho',_,fringeTerm_split base k f (lf o' ho'B f hf).1 (lf o' ho'B f hf).2,fun e he => ?_⟩
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl
          · exact List.mem_append_right _ (chainEnd_slot M fringe hf)
          · exact List.mem_append_left _ (List.mem_append_right _ (hostOut_slot M fringe hf))
      simp only [chordTerms]
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_,List.pairwise_append.mpr ⟨fp,ih,fun a ha b hb => ?_⟩⟩
      · rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨f,hf,k,hk,-,rfl⟩ := fringeTerms_mem base (j+1) (fringe o) b hb
          refine names_disjoint_of base (by omega) (liveTerm_split M base j o lo hoN)
            (fringeTerm_split base k f (lf o ho f hf).1 (lf o ho f hf).2) fun e he he' => ?_
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he he'
          rcases he with rfl | rfl <;> rcases he' with e' | e'
          · exact slot_ne M fringe nd ho ho (k := 0) (k' := 2) (by omega) (by omega) (by simp)
              (legName_slot M fringe hEnd ho) (e' ▸ chainEnd_slot M fringe hf)
          · exact slot_ne M fringe nd ho ho (k := 0) (k' := 1) (by omega) (by omega) (by simp)
              (legName_slot M fringe hEnd ho) (e' ▸ hostOut_slot M fringe hf)
          · exact slot_ne M fringe nd ho ho (k := 1) (k' := 2) (by omega) (by omega) (by simp)
              (hostName_slot M fringe o) (e' ▸ chainEnd_slot M fringe hf)
          · have n1 := slot_nodup M fringe nd ho (k := 1) (by omega)
            simp only [shapePiece] at n1
            exact (List.nodup_cons.mp n1).1 (e' ▸ List.mem_map_of_mem hf)
        · obtain ⟨k,hk,o',ho',ob,hsplit,hob⟩ := oldOf b hb
          refine names_disjoint_of base (by omega) (liveTerm_split M base j o lo hoN) hsplit fun e he he' => ?_
          refine apart o' ho' e ?_ e (hob e he') rfl
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl | rfl
          · exact List.mem_append_left _ (List.mem_append_left _ (legName_slot M fringe hEnd ho))
          · exact List.mem_append_left _ (List.mem_append_right _ (hostName_slot M fringe o))
      · obtain ⟨f,hf,ka,hka₁,hka₂,rfl⟩ := fringeTerms_mem base (j+1) (fringe o) a ha
        obtain ⟨k,hk,o',ho',ob,hsplit,hob⟩ := oldOf b hb
        refine names_disjoint_of base (by omega) (fringeTerm_split base ka f (lf o ho f hf).1 (lf o ho f hf).2)
          hsplit fun e he he' => ?_
        refine apart o' ho' e ?_ e (hob e he') rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl
        · exact List.mem_append_right _ (chainEnd_slot M fringe hf)
        · exact List.mem_append_left _ (List.mem_append_right _ (hostOut_slot M fringe hf))

include nd below hEnd in
/-- Within one corner of the segment the names are distinct. -/
theorem chordTerms_names_each : ∀ (j : ℕ) (run : List ℕ), (∀ o ∈ run, o ∈ M.blackDarts) →
    ∀ t ∈ chordTerms M fringe base j run, t.names.Nodup := by
  intro j run hB t ht
  rcases chordTerms_mem M fringe base j run t ht with ⟨o,ho,k,-,rfl⟩ | ⟨o,ho,f,hf,k,-,rfl⟩
  · have hoB := hB o ho
    have lo := below o hoB 0 (by omega) _ (legName_slot M fringe hEnd hoB)
    have hoN := below o hoB 1 (by omega) _ (hostName_slot M fringe o)
    have g := fun s => chordFresh_ge base k s
    rw [liveTerm_names]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    unfold chordFresh legName hostName at *
    refine ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega⟩,
      ⟨by omega,by omega,by omega⟩,⟨by omega,by omega⟩,by omega⟩
  · have hoB := hB o ho
    have le := below o hoB 2 (by omega) _ (chainEnd_slot M fringe hf)
    have lh := below o hoB 1 (by omega) _ (hostOut_slot M fringe hf)
    have ne : linkEnd f.leg f.links ≠ f.hostOut := fun e =>
      slot_ne M fringe nd hoB hoB (k := 2) (k' := 1) (by omega) (by omega) (by simp)
        (chainEnd_slot M fringe hf) (e ▸ hostOut_slot M fringe hf)
    rw [fringeTerm_names]
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    unfold chordFresh at *
    refine ⟨⟨by omega,by omega,by omega,by omega,ne⟩,⟨by omega,by omega,by omega,by omega⟩,
      ⟨by omega,by omega,by omega⟩,⟨by omega,by omega⟩,by omega⟩

include nd below hEnd in
/-- **The names of the segment are distinct** (Section 14). -/
theorem chordTerms_names_nodup (j : ℕ) (run : List ℕ) (ndr : run.Nodup)
    (hB : ∀ o ∈ run, o ∈ M.blackDarts) : ((chordTerms M fringe base j run).flatMap SegTerm.names).Nodup :=
  List.nodup_flatMap.mpr ⟨chordTerms_names_each M fringe base nd below hEnd j run hB,
    (chordTerms_pairwise M fringe base nd below hEnd j run ndr hB).imp fun h => fun e he he' => h e he he'⟩

end Distinct


end SymPlGH.Record.Direct
