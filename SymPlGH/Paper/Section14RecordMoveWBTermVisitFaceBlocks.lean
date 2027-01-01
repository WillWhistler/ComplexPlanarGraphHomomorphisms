module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitReading

/-!
# The unshaded bigon on records: the cups of a face sit side by side (Theorem 14.10, `The diagram`)

The sides of the cups of a face are distinct (`VisitCtx.faceCups_sides_nodup`): each is the leaving side of a visit
or the entering side of a later one, and the visits are distinct. With the two sides of each cup read one right after
the other around the face (`VisitCtx.cup_adj`), the new reading, read from its last item when a cup wraps, is made of
single items and cups (`VisitCtx.reading_cupBlocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- The sides of the cups of a run of visits are leaving sides of its visits or entering sides of all but the
first. -/
theorem tagCups_side_mem (r : Record) (V : WBVisitKeys) : ∀ (l : List (ℕ × Visit)) {x : ℕ × Option Bool},
    x ∈ (V.tagCups r l).flatMap (fun p => [p.2.1.ks, p.2.2.ks]) →
      (∃ a ∈ l, x = (V.leaveOf r a.2).ks) ∨ (∃ b ∈ l.tail, x = (V.enterOf r b.2).ks)
  | [], _, h => by simp [WBVisitKeys.tagCups] at h
  | [_], _, h => by simp [WBVisitKeys.tagCups] at h
  | a :: b :: l, x, h => by
    unfold WBVisitKeys.tagCups at h
    simp only [List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | h) | h
    · exact .inl ⟨a, List.mem_cons_self, h⟩
    · exact .inr ⟨b, List.mem_cons_self, h⟩
    · rcases tagCups_side_mem r V (b :: l) h with ⟨a', ha', h'⟩ | ⟨b', hb', h'⟩
      · exact .inl ⟨a', List.mem_cons_of_mem _ ha', h'⟩
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- **The sides of the cups of a run of distinct visits are distinct.** -/
theorem tagCups_sides_nodup (r : Record) (V : WBVisitKeys) : ∀ (l : List (ℕ × Visit)),
    (l.map Prod.snd).Nodup → (∀ p ∈ l, WBVisitKeys.visitOk r p.2) →
      ((V.tagCups r l).flatMap (fun p => [p.2.1.ks, p.2.2.ks])).Nodup
  | [], _, _ => by simp [WBVisitKeys.tagCups]
  | [_], _, _ => by simp [WBVisitKeys.tagCups]
  | a :: b :: l, hnd, hok => by
    have ih := tagCups_sides_nodup r V (b :: l) (List.nodup_cons.mp hnd).2
      (fun p hp => hok p (List.mem_cons_of_mem _ hp))
    have hna : a.2 ∉ (b :: l).map Prod.snd := (List.nodup_cons.mp hnd).1
    have hnb : b.2 ∉ l.map Prod.snd := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hoka := hok a List.mem_cons_self
    have hokb := hok b (List.mem_cons_of_mem _ List.mem_cons_self)
    unfold WBVisitKeys.tagCups
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih⟩⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨fun h => V.enterOf_ne_leaveOf r hokb hoka h.symm, fun h => ?_⟩
      rcases tagCups_side_mem r V (b :: l) h with ⟨a', ha', h'⟩ | ⟨b', hb', h'⟩
      · exact hna (by rw [V.leaveOf_inj r hoka (hok a' (List.mem_cons_of_mem _ ha')) h']; exact List.mem_map_of_mem ha')
      · exact V.enterOf_ne_leaveOf r (hok b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'))) hoka h'.symm
    · intro h
      rcases tagCups_side_mem r V (b :: l) h with ⟨a', ha', h'⟩ | ⟨b', hb', h'⟩
      · exact V.enterOf_ne_leaveOf r hokb (hok a' (List.mem_cons_of_mem _ ha')) h'
      · exact hnb (by
          rw [V.enterOf_inj r hokb (hok b' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'))) h']
          exact List.mem_map_of_mem hb')

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The sides of the cups of a face are distinct.** -/
theorem faceCups_sides_nodup (f : List ℕ × List (List RItem) × ℕ) :
    ((V.faceCups r f).flatMap fun cp => [cp.1.ks, cp.2.ks]).Nodup := by
  have h := tagCups_sides_nodup r V (V.visitTagged r) c.visits_nodup (fun p hp => c.visits_ok hp)
  unfold WBVisitKeys.faceCups
  rw [List.flatMap_map]
  refine List.Nodup.sublist ?_ h
  rw [List.flatMap_def, List.flatMap_def]
  exact ((List.filter_sublist).map _).flatten

/-- **The new reading of a face is made of single items and cups**, read from its last item when a cup wraps, when
its items have distinct keys and sides. -/
theorem reading_cupBlocks {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hnd : ((Record.faceReading (V.faceAfter r f)).map RItem.ks).Nodup) :
    CupBlocks (V.faceCups r f) (WBVisitKeys.startReading (V.faceCups r f) (Record.faceReading (V.faceAfter r f))) := by
  obtain ⟨hold, hcyc, -⟩ := c.visit_face_facts hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := c.si.facesNodup.2.1 f hf
  have hlen : f.2.1.length = f.1.length := c.si.facesNodup.2.2 f hf
  have hnd' : f.1.Nodup := (List.nodup_flatMap.mp c.si.facesNodup.1).1 f hf
  refine cupBlocks_of_adjacent (c.faceCups_sides_nodup f) hnd fun cp hcp => ?_
  rw [faceReading_new_eq hlt hnd' hlen hcyc V]
  exact c.cup_adj hf hold hcyc hcp

/-- **The reading of every face in the visit** (`ReadingSpot`), when the new readings have items with distinct keys
and sides. -/
theorem readingSpot (hnd : ∀ f ∈ r.faces, ((Record.faceReading (V.faceAfter r f)).map RItem.ks).Nodup)
    {fi : ℕ} (hfi : fi < r.faces.length) : V.ReadingSpot r fi := by
  have hf : WBVisitKeys.faceAt r fi ∈ r.faces := by
    unfold WBVisitKeys.faceAt
    rw [List.getD_eq_getElem _ _ hfi]
    exact List.getElem_mem hfi
  exact ⟨c.visit_reading_rotate hf, c.reading_cupBlocks hf (hnd _ hf)⟩

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
