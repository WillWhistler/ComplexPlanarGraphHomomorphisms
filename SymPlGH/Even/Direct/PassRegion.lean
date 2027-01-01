module

public import SymPlGH.Even.Direct.WriterPlanar
public import SymPlGH.Even.Direct.RenamedPath

/-!
# The corner pass keeps the drawing plane

See Section 14. The corner pass replaces the corner `[ℓ, a, h₀]` and the
fringe leaves of its host path by the bundling junction, the strip `[ℓ, B, g, B']`, the unbundling junction, the
leaves renamed and shifted to run from `a` to `h₀`, and the corner `[g, h₀, b]` (`Macro.isPlanar_passRegion`). The
moved leaves carry labels read from their names (`leafRowLabels`, `pathLabels`): each internal ribbon gets its two ends,
the host ribbon `a` the label of the boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

/-- The labels of the strips of a leg chain read from the leg `prev`. -/
def stemLabels : ℕ → List StripLink → List (List (ℕ × Bool))
  | _, [] => []
  | prev, (y₁, y₂, next, _) :: ls => [(prev, true), (y₁, false), (next, false), (y₂, false)] :: stemLabels next ls

/-- The labels of a fringe leaf whose incoming host end is `hin`. -/
def leafRowLabels (f : FringeLeaf) (hin : ℕ × Bool) : List (List (ℕ × Bool)) :=
  [(f.input, false), (f.leg, false)] ::
    (stemLabels f.leg f.links ++ [[(linkEnd f.leg f.links, true), hin, (f.hostOut, false)]])

/-- The labels of the leaves of a host path whose first incoming host end is `hin`. -/
def pathLabels : ℕ × Bool → List FringeLeaf → List (List (List (ℕ × Bool)))
  | _, [] => []
  | hin, f :: fs => leafRowLabels f hin :: pathLabels (f.hostOut, true) fs

/-- The labels of the stem rows are the ports of the link nodes. -/
theorem stemLabels_names (label : ℕ) : ∀ (prev : ℕ) (ls : List StripLink), (∀ l ∈ ls, l.2.2.2 = true) →
    (stemLabels prev ls).map (List.map Prod.fst) = (linkNodes label prev ls).map fun v => v.2.map Prod.fst
  | _, [], _ => rfl
  | prev, (y₁, y₂, next, fr) :: ls, fl => by
      have h₀ : fr = true := fl _ List.mem_cons_self
      subst h₀
      simp only [stemLabels, linkNodes, ↓reduceIte, List.map_cons, stripNode]
      rw [stemLabels_names label next ls fun l hl => fl l (List.mem_cons_of_mem _ hl)]

/-- The labels of the rows of a leaf are the ports of its nodes. -/
theorem leafRowLabels_names {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) (hin : ℕ × Bool)
    (fl : ∀ l ∈ f.links, l.2.2.2 = true) (h : hin.1 = f.hostIn) :
    (leafRowLabels f hin).map (List.map Prod.fst) = (FringeLeaf.nodes T f).map fun v => v.2.map Prod.fst := by
  simp only [leafRowLabels, FringeLeaf.nodes, List.map_cons, List.map_append, stemLabels_names (T.strip f.shore) _ _ fl]
  simp [decoderNode, cornerNode, h]

/-- The labels of the rows of a path are the ports of the nodes of its leaves. -/
theorem pathLabels_names {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (fs : List FringeLeaf) (hin : ℕ × Bool) (fin : ℕ), (∀ f ∈ fs, ∀ l ∈ f.links, l.2.2.2 = true) →
    HostPath hin.1 fs fin →
    List.Forall₂ (fun labs f => labs.map (List.map Prod.fst) =
      (FringeLeaf.nodes T f).map fun v => v.2.map Prod.fst) (pathLabels hin fs) fs
  | [], _, _, _, _ => List.Forall₂.nil
  | f :: fs, hin, fin, fl, hp => by
      refine List.Forall₂.cons (leafRowLabels_names T f hin (fl f List.mem_cons_self) hp.1.symm) ?_
      exact pathLabels_names T fs (f.hostOut, true) fin (fun g hg => fl g (List.mem_cons_of_mem _ hg)) hp.2

/-- The count of a label in the stem rows, in closed form. -/
theorem stemLabels_count (z : ℕ × Bool) : ∀ (prev : ℕ) (ls : List StripLink),
    (stemLabels prev ls).flatten.count z + ([(prev, false), (linkEnd prev ls, true)] : List (ℕ × Bool)).count z =
      (ls.flatMap fun l => [((l.1, false) : ℕ × Bool), (l.2.1, false)]).count z +
        ((linkLegs prev ls).map fun e => ((e, false) : ℕ × Bool)).count z +
        ((linkLegs prev ls).map fun e => ((e, true) : ℕ × Bool)).count z
  | prev, [] => by simp [stemLabels, linkEnd, linkLegs, List.count_cons]; omega
  | prev, (y₁, y₂, next, fr) :: ls => by
      have ih := stemLabels_count z next ls
      simp only [stemLabels, linkEnd, linkLegs, List.flatten_cons, List.flatMap_cons, List.map_cons,
        List.count_append, List.count_cons, List.count_nil] at ih ⊢
      omega

/-- The count of a label in the rows of a leaf, in closed form. -/
theorem leafRowLabels_count (z : ℕ × Bool) (f : FringeLeaf) (hin : ℕ × Bool) :
    (leafRowLabels f hin).flatten.count z =
      (hin :: [(f.hostOut, false)]).count z + ((leafOld f).map fun e => ((e, false) : ℕ × Bool)).count z +
        ((linkLegs f.leg f.links).map fun e => ((e, false) : ℕ × Bool)).count z +
        ((linkLegs f.leg f.links).map fun e => ((e, true) : ℕ × Bool)).count z := by
  have h := stemLabels_count z f.leg f.links
  have e : ((leafOld f).map fun e => ((e, false) : ℕ × Bool)) =
      (f.input, false) :: f.links.flatMap fun l => [((l.1, false) : ℕ × Bool), (l.2.1, false)] := by
    simp [leafOld, List.map_flatMap]
  rw [e]
  simp only [leafRowLabels, List.flatten_cons, List.flatten_append, List.flatten_nil, List.count_append,
    List.count_cons, List.count_nil, List.append_nil] at h ⊢
  omega

/-- The count of a label in the rows of a path, in closed form. -/
theorem pathLabels_count (z : ℕ × Bool) : ∀ (fs : List FringeLeaf) (hin : ℕ × Bool) (fin : ℕ), fs ≠ [] →
    HostPath hin.1 fs fin →
    (pathLabels hin fs).flatten.flatten.count z =
      (hin :: [(fin, false)]).count z + ((fs.flatMap leafOld).map fun e => ((e, false) : ℕ × Bool)).count z +
        ((pathInternal fs).map fun e => ((e, false) : ℕ × Bool)).count z +
        ((pathInternal fs).map fun e => ((e, true) : ℕ × Bool)).count z
  | [], _, _, ne, _ => absurd rfl ne
  | [f], hin, fin, _, hp => by
      obtain ⟨-, hf⟩ := hp
      simp only [HostPath] at hf
      have := leafRowLabels_count z f hin
      simp only [pathLabels, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons,
        List.flatMap_nil, pathInternal, hf] at this ⊢
      exact this
  | f :: g :: rest, hin, fin, _, hp => by
      have ih := pathLabels_count z (g :: rest) (f.hostOut, true) fin (List.cons_ne_nil _ _) hp.2
      have hl := leafRowLabels_count z f hin
      simp only [pathLabels, List.flatten_cons, List.flatten_append, pathInternal, List.flatMap_cons,
        List.map_cons, List.map_append, List.count_append, List.count_cons, List.count_nil] at ih hl ⊢
      omega

/-- The labels of the leaves of a list of fringe leaves, leaf by leaf. -/
theorem split_leafLabels {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (fs : List FringeLeaf) (labs : List (List (ℕ × Bool))),
    labs.map (List.map Prod.fst) = (fs.flatMap (FringeLeaf.nodes T)).map (fun v => v.2.map Prod.fst) →
    ∃ labss : List (List (List (ℕ × Bool))), labss.flatten = labs ∧
      List.Forall₂ (fun labs f => labs.map (List.map Prod.fst) =
        (FringeLeaf.nodes T f).map fun v => v.2.map Prod.fst) labss fs
  | [], labs, h => ⟨[], by simpa using h, List.Forall₂.nil⟩
  | f :: fs, labs, h => by
      rw [List.flatMap_cons, List.map_append] at h
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.mp h
      obtain ⟨labss, e, hf⟩ := split_leafLabels T fs l₂ h₂
      exact ⟨l₁ :: labss, by rw [List.flatten_cons, e], List.Forall₂.cons h₁ hf⟩

/-- A labelling of a block by the mates of another block with the same names. -/
theorem eq_map_flip_of_names : ∀ (W V : List (ℕ × Bool)), V.map Prod.fst = W.map Prod.fst →
    (∀ x ∈ V, x ∉ W) → V = W.map flipEnd'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | w :: W, v :: V, h, d => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, eq_map_flip_of_names W V h.2 fun x hx hw =>
        d x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hw),
        eq_flipEnd'_of_name h.1 fun e => d v List.mem_cons_self (e ▸ List.mem_cons_self)]

/-- **The old host path is linked** (Lemma 14.23): the reduced rows of the leaves of a host path
from `h` are linked from the
label `h` of its first host ribbon, when the labels are distinct. -/
theorem pathLinked_of_names : ∀ (rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))) (fs : List FringeLeaf)
    (h : ℕ × Bool) (fin : ℕ),
    List.Forall₂ (fun r f => r.1.map Prod.fst = crossNames [f.input] f.links ∧ r.2.1.1 = f.hostIn ∧
      r.2.2.1 = f.hostOut) rs fs →
    HostPath h.1 fs fin → (h :: (rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten).Nodup →
    PathLinked flipEnd' h rs ∧ (pathEnd h rs).1 = fin
  | [], [], h, fin, _, hp, _ => ⟨trivial, by simpa [pathEnd, HostPath] using hp.symm⟩
  | (C, u, v) :: rs, f :: fs, h, fin, List.Forall₂.cons hr hrs, hp, nd => by
      obtain ⟨-, hu, hv⟩ := hr
      have nu : u ≠ h := fun e => by
        subst e
        simp [List.nodup_cons] at nd
      have nd' : (v :: (rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten).Nodup := by
        refine nd.sublist ?_
        simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact List.Sublist.cons _ (List.sublist_append_of_sublist_right
          (List.Sublist.cons _ (List.Sublist.refl _)))
      obtain ⟨l, e⟩ := pathLinked_of_names rs fs v fin hrs (by rw [hv]; exact hp.2) nd'
      exact ⟨⟨eq_flipEnd'_of_name (by rw [hu, hp.1]) nu, l⟩, by simpa [pathEnd] using e⟩

/-- The last labels of a leaf row are its host input and output. -/
theorem leafRowLabels_last (f : FringeLeaf) (hin u v k : ℕ × Bool) (labs₀ : List (List (ℕ × Bool)))
    (e : leafRowLabels f hin = labs₀ ++ [[k, u, v]]) : u = hin ∧ v = (f.hostOut, false) := by
  have e' : ([(f.input, false), (f.leg, false)] :: stemLabels f.leg f.links) ++
      [[(linkEnd f.leg f.links, true), hin, (f.hostOut, false)]] = labs₀ ++ [[k, u, v]] := by
    rw [← e]; simp [leafRowLabels]
  have := (List.append_inj' e' rfl).2
  simp only [List.cons.injEq, and_true] at this
  exact ⟨this.2.1.symm, this.2.2.symm⟩

/-- **The new host path is linked** (Lemma 14.23): the reduced rows of the leaves labelled by
`pathLabels` read the labels
of their corners: the first incoming end `hin`, then mates. -/
theorem pathLabels_linked : ∀ (fs : List FringeLeaf) (hin : ℕ × Bool) (fin : ℕ)
    (rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))),
    List.Forall₂ (fun r labs => ∃ labs₀ k, labs = labs₀ ++ [[k, r.2.1, r.2.2]]) rs (pathLabels hin fs) →
    fs ≠ [] → HostPath hin.1 fs fin →
    ∃ C v rs', rs = (C, hin, v) :: rs' ∧ PathLinked flipEnd' v rs' ∧ pathEnd v rs' = (fin, false)
  | [], _, _, _, _, ne, _ => absurd rfl ne
  | [f], hin, fin, rs, h, _, hp => by
      obtain ⟨⟨C, u, v⟩, rs', ⟨labs₀, k, e⟩, h', rfl⟩ := List.forall₂_cons_right_iff.mp h
      obtain rfl := List.forall₂_nil_right_iff.mp h'
      obtain ⟨rfl, rfl⟩ := leafRowLabels_last f hin u v k labs₀ e
      have hf : fin = f.hostOut := hp.2
      exact ⟨C, (f.hostOut, false), [], rfl, trivial, by simp [pathEnd, hf]⟩
  | f :: g :: rest, hin, fin, rs, h, _, hp => by
      obtain ⟨⟨C, u, v⟩, rs', ⟨labs₀, k, e⟩, h', rfl⟩ := List.forall₂_cons_right_iff.mp h
      obtain ⟨rfl, rfl⟩ := leafRowLabels_last f hin u v k labs₀ e
      obtain ⟨C', v', rs'', rfl, l, en⟩ := pathLabels_linked (g :: rest) (f.hostOut, true) fin rs' h'
        (List.cons_ne_nil _ _) hp.2
      exact ⟨C, (f.hostOut, false), (C', (f.hostOut, true), v') :: rs'', rfl, ⟨by simp [flipEnd'], l⟩,
        by simpa [pathEnd] using en⟩

/-- The names of the rows match the given names pointwise. -/
theorem rows_names {β : Type} (F : β → List ℕ) : ∀ (rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)))
    (gs : List β), List.Forall₂ (fun r g => r.1.map Prod.fst = F g) rs gs →
    ((rs.map (·.1)).reverse.flatten).map Prod.fst = (gs.map F).reverse.flatten
  | [], [], _ => rfl
  | r :: rs, g :: gs, List.Forall₂.cons h hs => by
      simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.map_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rw [rows_names F rs gs hs, h]

/-- The count of a label in the rows, in closed form. -/
theorem rows_count (z : ℕ × Bool) : ∀ rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)),
    (rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten.count z =
      (rs.map (·.1)).reverse.flatten.count z + (rs.map (·.2.1)).count z + (rs.map (·.2.2)).count z
  | [] => rfl
  | r :: rs => by
      have := rows_count z rs
      simp only [List.map_cons, List.flatten_cons, List.reverse_cons, List.flatten_append, List.flatten_nil,
        List.append_nil, List.count_append, List.count_cons, List.count_nil] at this ⊢
      omega

/-- The inner host ends of a linked path: the start and the outgoing ends but the last. -/
def pathInner : (ℕ × Bool) → List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) → List (ℕ × Bool)
  | _, [] => []
  | h, (_, _, v) :: rs => h :: pathInner v rs

/-- The count of a label along a linked path of rows, in closed form. -/
theorem linked_count (z : ℕ × Bool) : ∀ (h : ℕ × Bool) (rs : List (List (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))),
    PathLinked flipEnd' h rs →
    [h].count z + (rs.map (·.2.1)).count z + (rs.map (·.2.2)).count z =
      [pathEnd h rs].count z + (pathInner h rs).count z + ((pathInner h rs).map flipEnd').count z
  | h, [], _ => by simp [pathEnd, pathInner]
  | h, (C, u, v) :: rs, hl => by
      obtain ⟨rfl, hl'⟩ := hl
      have := linked_count z v rs hl'
      simp only [pathEnd, pathInner, List.map_cons, List.count_cons, List.count_nil, List.count_singleton] at this ⊢
      omega

/-- The crossing ribbons of a path are the reversed crossing names of its leaves. -/
theorem pathCrossings_names (fs : List FringeLeaf) :
    ((pathCrossings fs).map Prod.fst).reverse = (fs.map fun f => crossNames [f.input] f.links).reverse.flatten := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [pathCrossings, List.flatMap_cons, List.map_append, List.reverse_append, List.map_cons,
        List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at ih ⊢
      rw [ih, crossNames_leafCrossings, List.reverse_reverse]

/-- The crossing names of a renamed leaf are the renamed crossing names. -/
theorem crossNames_rename (σ : ℕ → ℕ) (f : FringeLeaf) :
    crossNames [(renameLeaf σ f).input] (renameLeaf σ f).links = (crossNames [f.input] f.links).map σ := by
  simp [renameLeaf, crossNames_eq, List.map_reverse, List.map_map, Function.comp_def]

/-- Shifting a path does not change the crossing names of its leaves. -/
theorem shiftPath_crossNames (a h : ℕ) : ∀ gs : List FringeLeaf,
    (shiftPath a h gs).map (fun f => crossNames [f.input] f.links) = gs.map fun f => crossNames [f.input] f.links
  | [] => rfl
  | [f] => rfl
  | f :: g :: rest => by
      have := shiftPath_crossNames g.hostIn h (g :: rest)
      simp only [shiftPath, List.map_cons] at this ⊢
      rw [this]

/-- Shifting a path keeps the flags of its links. -/
theorem shiftPath_flags (a h : ℕ) : ∀ gs : List FringeLeaf, (∀ f ∈ gs, ∀ l ∈ f.links, l.2.2.2 = true) →
    ∀ f ∈ shiftPath a h gs, ∀ l ∈ f.links, l.2.2.2 = true
  | [], _ => fun f hf => absurd hf List.not_mem_nil
  | [g], fl => fun f hf => by
      simp only [shiftPath, List.mem_singleton] at hf
      subst hf; exact fl g List.mem_cons_self
  | g :: g' :: rest, fl => fun f hf => by
      simp only [shiftPath, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact fl g List.mem_cons_self
      · exact shiftPath_flags g'.hostIn h (g' :: rest) (fun f hf => fl f (List.mem_cons_of_mem _ hf)) f
          (by simpa [shiftPath] using hf)

/-- The flattened names of labelled rows match the given names. -/
theorem flatten_names {β : Type} (F : β → List MacroVertex) : ∀ (labss : List (List (List (ℕ × Bool))))
    (gs : List β), List.Forall₂ (fun labs g => labs.map (List.map Prod.fst) =
      (F g).map fun v => v.2.map Prod.fst) labss gs →
    labss.flatten.map (List.map Prod.fst) = (gs.flatMap F).map fun v => v.2.map Prod.fst
  | [], [], _ => rfl
  | l :: ls, g :: gs, List.Forall₂.cons h hs => by
      rw [List.flatten_cons, List.flatMap_cons, List.map_append, List.map_append, h, flatten_names F ls gs hs]

/-- The port labels of a drawing are labels of ribbons of the drawing. -/
theorem labels_portName (m : Macro) (wf : m.WellFormed) (R X : List MacroVertex) (hn : m.2.2.Perm (R ++ X))
    (labR labX : List (List (ℕ × Bool))) (hR : labR.map (List.map Prod.fst) = R.map fun v => v.2.map Prod.fst)
    (hX : labX.map (List.map Prod.fst) = X.map fun v => v.2.map Prod.fst) :
    ∀ y ∈ (labR ++ labX).flatten, y.1 ∈ m.ribbonNames := by
  intro y hy
  have h₁ : y.1 ∈ (labR ++ labX).flatten.map Prod.fst := List.mem_map_of_mem hy
  rw [List.map_flatten, List.map_append, hR, hX, ← List.map_append] at h₁
  obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp h₁
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  obtain ⟨q, hq, hqy⟩ := List.mem_map.mp hyl
  rw [← hqy]
  exact wf.ports v (hn.symm.subset hv) q hq

/-- A ribbon with both ports in the region has no port outside it. -/
theorem labX_not_internal (m : Macro) (wf : m.WellFormed) (R X : List MacroVertex) (hn : m.2.2.Perm (R ++ X))
    (labX : List (List (ℕ × Bool))) (hX : labX.map (List.map Prod.fst) = X.map fun v => v.2.map Prod.fst)
    (n : ℕ) (hc : (portList R).count n = 2) : ∀ y ∈ labX.flatten, y.1 ≠ n := by
  intro y hy e
  have h₁ : y.1 ∈ labX.flatten.map Prod.fst := List.mem_map_of_mem hy
  rw [List.map_flatten, hX] at h₁
  have hXn : 0 < (portList X).count n := by
    rw [List.count_pos_iff, ← e]
    simpa [portList, List.flatMap] using h₁
  have hRn : n ∈ portList R := List.count_pos_iff.mp (by omega)
  obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hRn
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpv
  have rib := wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) q hq
  have two := wf.twice _ rib
  have : (m.2.2.flatMap fun v => v.2.map Prod.fst).count q.1 = (portList R).count q.1 + (portList X).count q.1 := by
    rw [(hn.flatMap_right _).count_eq, List.flatMap_append, List.count_append]; rfl
  omega

/-- **The labels of a refilled region**, with the fresh labels apart from the boundary and the outside only. -/
theorem regionLabels_ok' (labR labR' labX : List (List (ℕ × Bool))) (Bnd Int Int' : List (ℕ × Bool))
    (hR : labR.flatten.Perm (Bnd ++ Int)) (hR' : labR'.flatten.Perm (Bnd ++ Int'))
    (nd : (labR ++ labX).flatten.Nodup) (mate : LabelsMated (labR ++ labX))
    (cInt : ∀ x ∈ Int, flipEnd' x ∈ Int) (cInt' : ∀ x ∈ Int', flipEnd' x ∈ Int') (ndInt' : Int'.Nodup)
    (fresh : ∀ x ∈ Int', ∀ y ∈ Bnd ++ labX.flatten, x.1 ≠ y.1) :
    (labR' ++ labX).flatten.Nodup ∧ LabelsMated (labR' ++ labX) := by
  have eq : (labR ++ labX).flatten.Perm ((Bnd ++ Int) ++ labX.flatten) := by
    rw [List.flatten_append]; exact hR.append_right _
  have eq' : (labR' ++ labX).flatten.Perm ((Bnd ++ Int') ++ labX.flatten) := by
    rw [List.flatten_append]; exact hR'.append_right _
  have nd₀ : ((Bnd ++ Int) ++ labX.flatten).Nodup := eq.nodup_iff.mp nd
  have ndBX : (Bnd ++ labX.flatten).Nodup := nd₀.sublist ((List.sublist_append_left Bnd Int).append_right _)
  have inOld : ∀ y, y ∈ Bnd ++ labX.flatten → y ∈ (labR ++ labX).flatten := fun y hy =>
    eq.symm.subset (by
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h)
  have notInt : ∀ y, y ∈ Bnd ++ labX.flatten → flipEnd' y ∉ Int := by
    intro y hy hi
    have hy' : y ∈ Int := by simpa [flipEnd'] using cInt _ hi
    have dis := List.nodup_append.mp nd₀
    rcases List.mem_append.mp hy with h | h
    · exact (List.nodup_append.mp dis.1).2.2 y h y hy' rfl
    · exact dis.2.2 y (List.mem_append_right _ hy') y h rfl
  refine ⟨eq'.nodup_iff.mpr ?_, fun r b hrb => ?_⟩
  · rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp ndBX).1, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨ndInt', (List.nodup_append.mp ndBX).2.1, fun x hx y hy e => ?_⟩
      exact fresh x hx y (List.mem_append_right _ hy) (by rw [e])
    · intro x hx y hy e
      rcases List.mem_append.mp hy with h | h
      · exact fresh y h x (List.mem_append_left _ hx) (by rw [e])
      · exact (List.nodup_append.mp ndBX).2.2 x hx y h e
  · have hm := eq'.subset hrb
    refine eq'.symm.subset ?_
    rcases List.mem_append.mp hm with h | h
    · rcases List.mem_append.mp h with h | h
      · have m₀ := eq.subset (mate r b (inOld _ (List.mem_append_left _ h)))
        rcases List.mem_append.mp m₀ with h' | h'
        · rcases List.mem_append.mp h' with h' | h'
          · exact List.mem_append_left _ (List.mem_append_left _ h')
          · exact absurd h' (notInt _ (List.mem_append_left _ h))
        · exact List.mem_append_right _ h'
      · exact List.mem_append_left _ (List.mem_append_right _ (cInt' _ h))
    · have m₀ := eq.subset (mate r b (inOld _ (List.mem_append_right _ h)))
      rcases List.mem_append.mp m₀ with h' | h'
      · rcases List.mem_append.mp h' with h' | h'
        · exact List.mem_append_left _ (List.mem_append_left _ h')
        · exact absurd h' (notInt _ (List.mem_append_right _ h))
      · exact List.mem_append_right _ h'

/-- Renaming leaves keeps the flags of their links. -/
theorem renameLeaf_flags (σ : ℕ → ℕ) (fs : List FringeLeaf) (fl : ∀ f ∈ fs, ∀ l ∈ f.links, l.2.2.2 = true) :
    ∀ f ∈ fs.map (renameLeaf σ), ∀ l ∈ f.links, l.2.2.2 = true := by
  intro f hf l hl
  obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  exact fl f₀ hf₀ l₀ hl₀

/-- **The corner pass keeps the drawing plane** (Section 14). -/
theorem Macro.isPlanar_passRegion {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m m' : Macro)
    (wf : m.WellFormed) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ w : ℕ)
    (X : List MacroVertex)
    (hn : m.2.2.Perm ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) ++ X))
    (hn' : m'.2.2.Perm (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w ++ X))
    (fsne : fs ≠ []) (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (flags : ∀ f ∈ fs, ∀ l ∈ f.links, l.2.2.2 = true)
    (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons) (aOld : a ∉ h₀ :: fs.flatMap leafRibbons)
    (freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g, B, B'], x ∉ m.2.1.map Prod.fst)
    (ndPass : ((fs.flatMap leafOld).map σ ++ [g, B, B']).Nodup)
    (planar : m.toMap.IsPlanar) : m'.toMap.IsPlanar := by
  -- the internal ribbons of the path are ribbons of the drawing, apart from the fresh ones
  have ndFresh : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs))).Nodup := by
    have perm := leafRibbons_perm fs h₀ fsne
    rw [pathFinish_of_hostPath fs h₀ b pathOld] at perm
    have ndRib : (h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld)).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndOld).1 (perm.symm.subset h),
        perm.nodup_iff.mp (List.nodup_cons.mp ndOld).2⟩
    have ndI : (h₀ :: pathInternal fs).Nodup := by
      refine ndRib.sublist (List.Sublist.cons_cons _ ?_)
      exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
    have inM : ∀ n ∈ h₀ :: pathInternal fs, n ∈ m.2.1.map Prod.fst := by
      intro n hn₀
      have c := cornerPath_internal_count T (T.L.corner s) ℓ a h₀ b fs pathOld fsne ndOld ℓOld aOld n hn₀
      have hRn : n ∈ SymPlGH.Record.Direct.portList
          (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) :=
        List.count_pos_iff.mp (by omega)
      obtain ⟨v, hv, hpv⟩ := List.mem_flatMap.mp hRn
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpv
      exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) q hq
    have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs)) =
        ((fs.flatMap leafOld).map σ ++ [g, B, B']) ++ (h₀ :: pathInternal fs) := by simp
    rw [e]
    exact List.nodup_append.mpr ⟨ndPass, ndI, fun x hx y hy exy => freshNew x hx (exy ▸ inM y hy)⟩
  refine Macro.isPlanar_of_regionSteps m m' wf _ _ X hn hn' ?_ planar
  intro labR labX hR hX nd mate
  have portName := labels_portName m wf _ X hn labR labX hR hX
  have outside := labX_not_internal m wf _ X hn labX hX
  -- the old labels: the corner and the leaves
  obtain ⟨cRow, labsL, rfl, hc, hL⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨c₀, c₁, c₂, rfl, hc₀, hc₁, hc₂⟩ := three_of_map_fst (by simpa [cornerNode] using hc)
  obtain ⟨labss, rfl, hF⟩ := split_leafLabels T fs labsL hL
  have nd₁ := nd
  rw [List.flatten_append, List.flatten_cons] at nd₁
  have ndL : labss.flatten.flatten.Nodup := (List.nodup_append.mp (List.nodup_append.mp nd₁).1).2.1
  obtain ⟨rs, IntL, hrs, -, hpL, hc_l, stepsL⟩ := leavesRows_steps T fs labss [[c₀, c₁, c₂]] flags hF ndL
  have ndRows : (c₂ :: (rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten).Nodup := by
    have h₁ : ([c₀, c₁, c₂] ++ labss.flatten.flatten).Nodup := (List.nodup_append.mp nd₁).1
    have h₂ : ([c₀, c₁, c₂] ++ ((rs.map fun r => r.1 ++ [r.2.1, r.2.2]).flatten ++ IntL)).Nodup :=
      ((hpL.append_left _).nodup_iff).mp h₁
    refine h₂.sublist ?_
    simp only [List.cons_append, List.nil_append]
    exact List.Sublist.cons _ (List.Sublist.cons _ (List.Sublist.cons_cons _ (List.sublist_append_left _ _)))
  obtain ⟨hl, hend⟩ := pathLinked_of_names rs fs c₂ b hrs (by rw [hc₂]; exact pathOld) ndRows
  set W := (rs.map (·.1)).reverse.flatten with hW
  set vk := pathEnd c₂ rs with hvk
  -- the new labels
  set fsN := shiftPath a h₀ (fs.map (renameLeaf σ)) with hfsN
  set ξ := pathCrossings fs with hξ
  set U : List (ℕ × Bool) := ξ.map fun p => (σ p.1, true) with hU
  set labR' : List (List (ℕ × Bool)) := [(B', true) :: W, [c₀, (B, false), (g, false), (B', false)],
    U ++ [(B, true)]] ++ ((pathLabels c₁ fsN).flatten ++ [[(g, true), (h₀, true), vk]]) with hlabR'
  set N := (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (h₀ :: pathInternal fs)) with hN
  -- facts on the paths
  have fsNne : fsN ≠ [] := shiftPath_ne_nil h₀ a _ (by simpa using fsne)
  have pathN : HostPath c₁.1 fsN h₀ := by
    rw [hc₁]; exact hostPath_shift h₀ _ h₀ b a (by simpa using fsne) (hostPath_rename σ fs h₀ b pathOld)
  have flagsN := shiftPath_flags a h₀ _ (renameLeaf_flags σ fs flags)
  have oldN : fsN.flatMap leafOld = (fs.flatMap leafOld).map σ := by rw [hfsN, leafOld_shift, leafOld_rename]
  have intN : pathInternal fsN = pathInternal fs := by rw [hfsN, pathInternal_shift, pathInternal_rename]
  have permξ : (ξ.map Prod.fst).Perm (fs.flatMap leafOld) := pathCrossings_perm fs
  have ndRib : (h₀ :: b :: (pathInternal fs ++ fs.flatMap leafOld)).Nodup := by
    have perm := leafRibbons_perm fs h₀ fsne
    rw [pathFinish_of_hostPath fs h₀ b pathOld] at perm
    exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ndOld).1 (perm.symm.subset h),
      perm.nodup_iff.mp (List.nodup_cons.mp ndOld).2⟩
  have Wnames : W.map Prod.fst = (ξ.map Prod.fst).reverse := by
    rw [hW, rows_names (fun f => crossNames [f.input] f.links) rs fs (List.Forall₂.imp (fun _ _ h => h.1) hrs), hξ,
      pathCrossings_names]
  have vkName : vk.1 = b := hend
  have hleaves := flatten_names (FringeLeaf.nodes T) _ _ (pathLabels_names T fsN c₁ h₀ flagsN pathN)
  -- the names of the new rows
  have namesN : labR'.map (List.map Prod.fst) =
      (bundlePassNodes T s σ fs ℓ a b h₀ g B B' e₀ w).map fun v => v.2.map Prod.fst := by
    simp only [hlabR', bundlePassNodes, List.map_append, List.map_cons, List.map_nil, ← hfsN, hleaves]
    simp [bundleNode, unbundleNode, stripNode, cornerNode, Wnames, hc₀, vkName, hU, hξ, List.map_reverse,
      List.map_map, Function.comp_def]
  -- the counts of the old and the new labels
  have pOld : ([c₀, c₁, c₂] :: labss.flatten).flatten.Perm
      (([c₀, c₁, vk] ++ W) ++ (pathInner c₂ rs ++ (pathInner c₂ rs).map flipEnd' ++ IntL)) := by
    rw [List.perm_iff_count]; intro z
    have h₁ := hpL.count_eq z
    have h₂ := rows_count z rs
    have h₃ := linked_count z c₂ rs hl
    rw [← hvk] at h₃
    rw [← hW] at h₂
    simp only [List.flatten_cons, List.count_append, List.count_cons, List.count_nil] at h₁ h₂ h₃ ⊢
    omega
  have Uperm : U.Perm (((fs.flatMap leafOld).map σ).map fun e => ((e, true) : ℕ × Bool)) := by
    have := (permξ.map σ).map fun e => ((e, true) : ℕ × Bool)
    simpa [hU, List.map_map, Function.comp_def] using this
  have pNew : labR'.flatten.Perm (([c₀, c₁, vk] ++ W) ++
      (N.map (fun e => ((e, false) : ℕ × Bool)) ++ N.map fun e => ((e, true) : ℕ × Bool))) := by
    rw [List.perm_iff_count]; intro z
    have h₁ := pathLabels_count z fsN c₁ h₀ fsNne pathN
    have h₂ := Uperm.count_eq z
    rw [oldN, intN] at h₁
    simp only [hlabR', hN, List.flatten_append, List.flatten_cons, List.flatten_nil, List.map_append,
      List.map_cons, List.count_append, List.count_cons, List.count_nil, List.append_nil] at h₁ h₂ ⊢
    omega
  have cOld : ∀ x ∈ pathInner c₂ rs ++ (pathInner c₂ rs).map flipEnd' ++ IntL,
      flipEnd' x ∈ pathInner c₂ rs ++ (pathInner c₂ rs).map flipEnd' ++ IntL := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        rw [flipEnd'_flipEnd']; exact List.mem_append_left _ (List.mem_append_left _ hy)
    · exact List.mem_append_right _ (hc_l x h)
  have cNew : ∀ x ∈ N.map (fun e => ((e, false) : ℕ × Bool)) ++ N.map (fun e => ((e, true) : ℕ × Bool)),
      flipEnd' x ∈ N.map (fun e => ((e, false) : ℕ × Bool)) ++ N.map (fun e => ((e, true) : ℕ × Bool)) := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_right _ (List.mem_map.mpr ⟨n, hn, rfl⟩)
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨n, hn, rfl⟩)
  have ndNew : (N.map (fun e => ((e, false) : ℕ × Bool)) ++ N.map fun e => ((e, true) : ℕ × Bool)).Nodup := by
    refine List.nodup_append.mpr ⟨ndFresh.map fun a b h => by simpa using h, ndFresh.map fun a b h => by simpa using h,
      fun x hx y hy e => ?_⟩
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n', -, rfl⟩ := List.mem_map.mp hy
    simp at e
  have yIn : ∀ y ∈ ([c₀, c₁, vk] ++ W) ++ labX.flatten, y ∈ (([c₀, c₁, c₂] :: labss.flatten) ++ labX).flatten := by
    intro y hy
    rw [List.flatten_append]
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_left _ (pOld.symm.subset (List.mem_append_left _ h))
    · exact List.mem_append_right _ h
  have internalOld : ∀ n ∈ h₀ :: pathInternal fs, n ∈ h₀ :: fs.flatMap leafRibbons := by
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist fs).subset hn)
  have freshN : ∀ x ∈ N.map (fun e => ((e, false) : ℕ × Bool)) ++ N.map (fun e => ((e, true) : ℕ × Bool)),
      ∀ y ∈ ([c₀, c₁, vk] ++ W) ++ labX.flatten, x.1 ≠ y.1 := by
    intro x hx y hy e
    have xN : x.1 ∈ N := by
      rcases List.mem_append.mp hx with h | h <;> obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h <;> exact hn
    have yName := portName y (yIn y hy)
    rw [hN, List.mem_append] at xN
    rcases xN with h | h
    · exact freshNew x.1 (List.mem_append_left _ h) (e ▸ yName)
    rcases List.mem_cons.mp h with h | h
    · exact freshNew x.1 (List.mem_append_right _ (by simp [h])) (e ▸ yName)
    rcases List.mem_cons.mp h with h | h
    · exact freshNew x.1 (List.mem_append_right _ (by simp [h])) (e ▸ yName)
    rcases List.mem_cons.mp h with h | h
    · exact freshNew x.1 (List.mem_append_right _ (by simp [h])) (e ▸ yName)
    -- an internal ribbon of the path
    rcases List.mem_append.mp hy with hy | hy
    · have nd₂ := List.nodup_cons.mp ndRib
      have nd₃ := List.nodup_cons.mp nd₂.2
      rcases List.mem_append.mp hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        · exact ℓOld (by rw [← hc₀, ← e]; exact internalOld _ h)
        · exact aOld (by rw [← hc₁, ← e]; exact internalOld _ h)
        · rw [vkName] at e
          rcases List.mem_cons.mp h with h | h
          · exact nd₂.1 (by rw [← e, h]; exact List.mem_cons_self)
          · exact nd₃.1 (by rw [← e]; exact List.mem_append_left _ h)
      · have yW : y.1 ∈ fs.flatMap leafOld := by
          have : y.1 ∈ W.map Prod.fst := List.mem_map_of_mem hy
          rw [Wnames, List.mem_reverse] at this
          exact permξ.subset this
        rcases List.mem_cons.mp h with h | h
        · have : h₀ ∈ fs.flatMap leafOld := by rw [← h, e]; exact yW
          exact nd₂.1 (List.mem_cons_of_mem _ (List.mem_append_right _ this))
        · exact (List.nodup_append.mp nd₃.2).2.2 _ h _ yW e
    · exact outside x.1 (cornerPath_internal_count T (T.L.corner s) ℓ a h₀ b fs pathOld fsne ndOld ℓOld aOld x.1 h)
        y hy e.symm
  obtain ⟨nd', mate'⟩ := regionLabels_ok' _ labR' labX _ _ _ pOld pNew nd mate cOld cNew ndNew freshN
  refine ⟨labR', [c₀, c₁, vk] ++ W, namesN, nd', mate', ?_, ?_⟩
  · refine .perm _ (labss.flatten ++ [[c₀, c₁, c₂]]) _ (List.perm_append_singleton _ _).symm ?_
    refine stepsL.trans (.perm _ ([c₀, c₁, c₂] :: ((rs.map fun r => r.1 ++ [r.2.1, r.2.2]) ++ [])) _ ?_ ?_)
    · rw [List.append_nil]; exact List.perm_append_singleton _ _
    · exact passOld_steps flipEnd' c₀ c₁ c₂ rs [] hl
  · have ndR' : labR'.flatten.Nodup := by
      have h := nd'
      rw [List.flatten_append] at h
      exact (List.nodup_append.mp h).1
    have ndN : (pathLabels c₁ fsN).flatten.flatten.Nodup := by
      refine ndR'.sublist ?_
      rw [hlabR', List.flatten_append, List.flatten_append]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    obtain ⟨rs', IntN, hrs', hrl', hpN, -, stepsN⟩ := leavesRows_steps T fsN (pathLabels c₁ fsN)
      [[(g, true), (h₀, true), vk], U ++ [(B, true)], [c₀, (B, false), (g, false), (B', false)], (B', true) :: W]
      flagsN (pathLabels_names T fsN c₁ h₀ flagsN pathN) ndN
    obtain ⟨C₁, v₁, rs'', rfl, hl', hend'⟩ := pathLabels_linked fsN c₁ h₀ rs' hrl' fsNne pathN
    have W'n : ((rs''.map (·.1)).reverse.flatten ++ C₁).map Prod.fst = ((ξ.map Prod.fst).reverse).map σ := by
      have h₁ := rows_names (fun f => crossNames [f.input] f.links) ((C₁, c₁, v₁) :: rs'') fsN
        (List.Forall₂.imp (fun _ _ h => h.1) hrs')
      have h₂ : fsN.map (fun f => crossNames [f.input] f.links) =
          fs.map fun f => (crossNames [f.input] f.links).map σ := by
        rw [hfsN, shiftPath_crossNames, List.map_map]
        exact List.map_congr_left fun f _ => crossNames_rename σ f
      rw [h₂] at h₁
      simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil] at h₁
      rw [h₁, hξ, pathCrossings_names]
      simp [List.map_flatten, List.map_reverse, List.map_map, Function.comp_def]
    have Un : U.reverse.map Prod.fst = ((rs''.map (·.1)).reverse.flatten ++ C₁).map Prod.fst := by
      rw [W'n, hU]; simp [List.map_reverse, List.map_map, Function.comp_def]
    have disj : ∀ x ∈ U.reverse, x ∉ (rs''.map (·.1)).reverse.flatten ++ C₁ := by
      intro x hxU hxW
      have cU : 0 < U.count x := List.count_pos_iff.mpr (List.mem_reverse.mp hxU)
      have cW : 0 < ((rs''.map (·.1)).reverse.flatten ++ C₁).count x := List.count_pos_iff.mpr hxW
      have r := rows_count x ((C₁, c₁, v₁) :: rs'')
      have q := hpN.count_eq x
      have one := List.nodup_iff_count_le_one.mp ndR' x
      simp only [List.map_cons, List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.count_append] at r q cW
      simp only [hlabR', List.flatten_append, List.flatten_cons, List.flatten_nil, List.count_append,
        List.count_cons, List.count_nil, List.append_nil] at one
      omega
    have hUeq : U = (((rs''.map (·.1)).reverse.flatten ++ C₁).map flipEnd').reverse := by
      have := eq_map_flip_of_names _ U.reverse Un disj
      rw [← this, List.reverse_reverse]
    have hWne : (rs''.map (·.1)).reverse.flatten ++ C₁ ≠ [] := by
      intro h
      obtain ⟨f₁, fs₁, hf⟩ := List.exists_cons_of_ne_nil fsNne
      have hrs₁ := hrs'
      rw [hf] at hrs₁
      have hC := (List.forall₂_cons.mp hrs₁).1.1
      rw [(List.append_eq_nil_iff.mp h).2, crossNames_eq] at hC
      simp at hC
    refine .perm _ ((pathLabels c₁ fsN).flatten ++ [[(g, true), (h₀, true), vk], U ++ [(B, true)],
      [c₀, (B, false), (g, false), (B', false)], (B', true) :: W]) _ ?_ (stepsN.trans ?_)
    · rw [hlabR', List.perm_iff_count]; intro z
      simp only [List.count_append, List.count_cons, List.count_nil, List.cons_append, List.nil_append]
      omega
    · have key := passNew_steps flipEnd' flipEnd'_flipEnd' c₀ c₁ vk (g, false) (B, false) (B', false) v₁ C₁ W rs''
        [] hl' hWne
      rw [hend'] at key
      rw [hUeq]
      exact key


end SymPlGH.Record.Direct
