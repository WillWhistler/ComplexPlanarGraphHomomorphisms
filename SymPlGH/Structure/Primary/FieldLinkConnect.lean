module

public import SymPlGH.Structure.Primary.FieldLinkValue

/-!
# The corner links connect the midpoints

Lemma 10.3: the chains connect all midpoints, by connectedness. Around an
old vertex the half-edges follow each other in the rotation, and the link of a half-edge
joins its midpoint to the midpoint of the next half-edge; at a port the designated edge to
the apex interrupts the chain once. Writing the row of the old vertex with the designated
dart last, consecutive half-edges are joined by inner links (`linked_at`), and
midpoints sharing an old vertex are linked; connectedness of the field network then links
all midpoints (`midpoints_linked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n)

/-- Two midpoints joined by an inner link. -/
def LinkJoined (μ μ' : N.M) : Prop := ∃ ℓ : N.InnerLink, N.linkSrcMid ℓ = μ ∧ N.linkDstMid ℓ = μ'

/-- The dart of a half-edge at its old vertex. -/
abbrev halfDart (h : N.H) : Dart (Fin n ⊕ N.H) := (.inr h, false)

/-- The reverse of a half dart starts at its midpoint. -/
theorem halfDart_far (h : N.H) :
    (N.graph.dartPair (reversePerm _ (N.halfDart h))).1 = some (.inr (.inr (N.mid h))) := rfl

/-- Half darts start at old vertices. -/
theorem halfDart_old (h : N.H) : N.IsOld (N.graph.dartPair (N.halfDart h)).1 :=
  N.dst_old_or_none (.inr h)

/-- **The link of a half-edge followed by a half-edge** joins their midpoints. -/
theorem linkJoined_of_next (h h' : N.H) (next : N.rows.rotation (N.halfDart h) = N.halfDart h') :
    N.LinkJoined (N.mid h) (N.mid h') := by
  let a : N.centres.Spoke := ⟨N.halfDart h, N.halfDart_old h⟩
  have hs : N.linkGraph.src (.inr a) = some (.inr (.inr (N.mid h))) := N.halfDart_far h
  have hd : N.linkGraph.dst (.inr a) = some (.inr (.inr (N.mid h'))) := by
    change (N.graph.dartPair (reversePerm _ (N.rows.rotation (N.halfDart h)))).1 = _
    rw [next]
    exact N.halfDart_far h'
  let ℓ : N.InnerLink := ⟨a, by rw [hs]; simp, by rw [hd]; simp⟩
  refine ⟨ℓ, ?_, ?_⟩
  · have e := hs.symm.trans (N.link_src ℓ.val ℓ.property.1).choose_spec
    simp only [Option.some.injEq, Sum.inr.injEq] at e
    exact e.symm
  · have e := hd.symm.trans (N.link_dst ℓ.val ℓ.property.2).choose_spec
    simp only [Option.some.injEq, Sum.inr.injEq] at e
    exact e.symm

/-- A dart at an old vertex is the dart of a half-edge ending there or the designated dart of
the port. -/
theorem dart_at_old (w : Fin n ⊕ N.V) (d : Dart (Fin n ⊕ N.H))
    (hd : (N.graph.dartPair d).1 = some (oldVertex w)) :
    (∃ h, d = N.halfDart h ∧ N.halfEnd h = w) ∨ (∃ i, w = .inl i ∧ d = ((.inl i : Fin n ⊕ N.H), false)) := by
  obtain ⟨e, b⟩ := d
  rcases e with i | h <;> cases b
  · right
    refine ⟨i, ?_, rfl⟩
    change some (Sum.inl i) = some (oldVertex w) at hd
    rcases w with j | v
    · simp [oldVertex] at hd
      rw [hd]
    · simp [oldVertex] at hd
  · cases hd
  · left
    refine ⟨h, rfl, ?_⟩
    change some (halfDst (M := N.M) N.old h) = some (oldVertex w) at hd
    have := Option.some_injective _ hd
    unfold halfDst at this
    have inj : Function.Injective (oldVertex (n := n) (V := N.V) (M := N.M)) := by
      rintro (a | a) (b | b) e <;> simp_all [oldVertex]
    exact inj this
  · change some (Sum.inr (Sum.inr (N.mid h))) = some (oldVertex w) at hd
    rcases w with j | v <;> simp [oldVertex] at hd

/-- Along a stretch of the row of an old vertex made of half-edge darts, the midpoints are
linked. -/
theorem linked_along (l : List (Dart (Fin n ⊕ N.H)))
    (perm : ∀ c (hc : c + 1 < l.length), N.rows.rotation l[c] = l[c + 1])
    (a : ℕ) (ha : a < l.length) (ha' : ∃ h, l[a] = N.halfDart h) :
    ∀ b (hb : b < l.length), a ≤ b →
      (∀ c (hc : c < l.length), a ≤ c → c ≤ b → ∃ h, l[c] = N.halfDart h) →
      ∀ h h', l[a] = N.halfDart h → l[b] = N.halfDart h' → Relation.EqvGen N.LinkJoined (N.mid h) (N.mid h') := by
  intro b
  induction b with
  | zero =>
      intro hb hab _ h h' e e'
      have : a = 0 := by omega
      subst this
      rw [e] at e'
      cases e'
      exact Relation.EqvGen.refl _
  | succ c ih =>
      intro hb hab all h h' e e'
      by_cases hac : a = c + 1
      · subst hac
        rw [e] at e'
        cases e'
        exact Relation.EqvGen.refl _
      · obtain ⟨hc, ec⟩ := all c (by omega) (by omega) (by omega)
        have prev := ih (by omega) (by omega) (fun d hd h1 h2 => all d hd h1 (by omega)) h hc e ec
        have next := perm c hb
        rw [ec, e'] at next
        exact prev.trans _ _ _ (Relation.EqvGen.rel _ _ (N.linkJoined_of_next hc h' next))

/-- **Midpoints of half-edges at one old vertex are linked.** -/
theorem linked_at (w : Fin n ⊕ N.V) (h h' : N.H) (hw : N.halfEnd h = w) (hw' : N.halfEnd h' = w) :
    Relation.EqvGen N.LinkJoined (N.mid h) (N.mid h') := by
  let u : Option (Fin n ⊕ (N.V ⊕ N.M)) := some (oldVertex w)
  let l0 := N.rows.row u
  have hostOf (d : Dart (Fin n ⊕ N.H)) (hd : d ∈ l0) : (N.graph.dartPair d).1 = u :=
    (N.rows.mem u d).mp hd
  have halfMem (k : N.H) (hk : N.halfEnd k = w) : N.halfDart k ∈ l0 := by
    apply (N.rows.mem u _).mpr
    change some (halfDst (M := N.M) N.old k) = some (oldVertex w)
    rw [← hk]
    rfl
  -- a rotation of the row with the designated dart, if any, in last position
  obtain ⟨s, lastOuter⟩ : ∃ s, ∀ c (hc : c < (l0.rotate s).length),
      (∃ k, (l0.rotate s)[c] = N.halfDart k) ∨ c + 1 = (l0.rotate s).length := by
    by_cases port : ∃ i, w = .inl i
    · obtain ⟨i, rfl⟩ := port
      have mem : (((.inl i : Fin n ⊕ N.H), false) : Dart _) ∈ l0 :=
        (N.rows.mem u _).mpr rfl
      obtain ⟨p, hp, ep⟩ := List.getElem_of_mem mem
      refine ⟨p + 1, fun c hc => ?_⟩
      have inRow : (l0.rotate (p + 1))[c] ∈ l0 := (List.mem_rotate).mp (List.getElem_mem _)
      rcases N.dart_at_old _ _ (hostOf _ inRow) with ⟨k, ek, _⟩ | ⟨j, ej, ed⟩
      · exact .inl ⟨k, ek⟩
      · right
        have ji : j = i := (Sum.inl_injective ej).symm
        subst ji
        rw [List.getElem_rotate] at ed
        have := (List.Nodup.getElem_inj_iff (N.rows.nodup u)).mp (ed.trans ep.symm)
        have len : (l0.rotate (p + 1)).length = l0.length := List.length_rotate _ _
        rw [len]
        rw [len] at hc
        have hpl : p < l0.length := hp
        have hmod : (c + (p + 1)) % l0.length = p := this
        have dm := Nat.div_add_mod (c + (p + 1)) l0.length
        rw [hmod] at dm
        rcases hk : (c + (p + 1)) / l0.length with _ | _ | k
        · rw [hk] at dm; omega
        · rw [hk] at dm; omega
        · rw [hk] at dm
          have : l0.length * (k + 1 + 1) = l0.length * k + 2 * l0.length := by ring
          omega
    · refine ⟨0, fun c hc => .inl ?_⟩
      have inRow : (l0.rotate 0)[c] ∈ l0 := (List.mem_rotate).mp (List.getElem_mem _)
      rcases N.dart_at_old _ _ (hostOf _ inRow) with ⟨k, ek, _⟩ | ⟨j, ej, _⟩
      · exact ⟨k, ek⟩
      · exact absurd ⟨j, ej⟩ port
  set l := l0.rotate s with hl
  have nodup : l.Nodup := List.nodup_rotate.mpr (N.rows.nodup u)
  have perm : ∀ c (hc : c + 1 < l.length), N.rows.rotation l[c] = l[c + 1] := by
    intro c hc
    rw [RotationRows.rotation_apply, hostOf _ ((List.mem_rotate).mp (List.getElem_mem _)),
      ← List.formPerm_rotate _ (N.rows.nodup u) s]
    exact List.formPerm_apply_lt_getElem _ nodup c hc
  obtain ⟨a, ha, ea⟩ := List.getElem_of_mem ((List.mem_rotate (n := s)).mpr (halfMem h hw))
  obtain ⟨b, hb, eb⟩ := List.getElem_of_mem ((List.mem_rotate (n := s)).mpr (halfMem h' hw'))
  have notLast (c : ℕ) (hc : c < l.length) (k : N.H) (e : l[c] = N.halfDart k) (d : ℕ)
      (hd : d < l.length) (hcd : d ≤ c) : ∃ k', l[d] = N.halfDart k' := by
    rcases lastOuter d hd with ok | last
    · exact ok
    · have dc : d = c := by omega
      subst dc
      exact ⟨k, e⟩
  rcases le_total a b with hab | hba
  · exact N.linked_along l perm a ha ⟨h, ea⟩ b hb hab
      (fun c hc h1 h2 => notLast b hb h' eb c hc h2) h h' ea eb
  · exact (N.linked_along l perm b hb ⟨h', eb⟩ a ha hba
      (fun c hc h1 h2 => notLast a ha h ea c hc h2) h' h eb ea).symm

/-- Two midpoints with half-edges to a common old vertex. -/
def ShareOld (μ μ' : N.M) : Prop := ∃ h h', N.mid h = μ ∧ N.mid h' = μ' ∧ N.halfEnd h = N.halfEnd h'

/-- **The corner links connect all midpoints** of a connected field network. -/
theorem midpoints_linked (connected : ∀ μ μ', Relation.EqvGen N.ShareOld μ μ') (μ μ' : N.M) :
    Relation.EqvGen N.LinkJoined μ μ' := by
  induction connected μ μ' with
  | rel u v huv =>
      obtain ⟨h, h', rfl, rfl, e⟩ := huv
      exact N.linked_at _ h h' rfl e.symm
  | refl => exact Relation.EqvGen.refl _
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

end FieldNetwork

end SymPlGH.Structure.Primary
