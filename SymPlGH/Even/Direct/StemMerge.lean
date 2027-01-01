module

public import SymPlGH.Even.Direct.MergeStep
public import SymPlGH.Even.Direct.Degree.DegreeTwo
public import SymPlGH.Even.Direct.RenamedPath

/-!
# The stem of a degree-two vertex identifies ribbons: one step of a writer

Lemma 14.8 (the corner leaf of `z` with its root tree and the
passages on its stem is a leaf of `Fz`; summed over its colours it is the host identity and the
identity of every crossed wire). On the whole drawing: the COPY node of `z` with one leg `r₀`, the
chain of strips of its stem and its corner coupon `(a → b)` are removed with the leg ribbons, the host
ribbon `b` is merged into `a` and the outgoing `Y` ribbon of every strip into the incoming one
(`stem_region`, `macroDenote_mergeRegion`).

* `stemPairs`, `ReplayTable.macroDenote_mergeStem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The ribbons identified by the stem of a degree-two vertex: `b` into `a`, and the second `Y`
ribbon of every strip into the first. -/
def stemPairs (a b : ℕ) (links : List StripLink) : List (ℕ × ℕ) := (a,b) :: links.map fun l => (l.1,l.2.1)

/-- The count of a name among the `y`-names of links is the sum of its counts in the two components. -/
theorem count_flatMap_pair (links : List StripLink) (x : ℕ) :
    (links.flatMap fun l => [l.1,l.2.1]).count x = (links.map fun l => l.1).count x + (links.map fun l => l.2.1).count x := by
  induction links with
  | nil => rfl
  | cons l rest ih =>
      simp only [List.flatMap_cons,List.map_cons,List.count_append,List.count_cons,List.count_nil,ih]
      omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A one-legged copy node has tensor one. -/
theorem vertexTensor_copy_single (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (r₀ x : ℕ) (cr : c r₀ = [x]) :
    vertexTensor T.alphabet ws word c (copyNode T.L [r₀]) = 1 := by
  rw [vertexTensor_copyNode T.physical]
  simp [AllEqual,cr]

/-- **The stem of a degree-two vertex identifies ribbons, on the drawing** (Section 14): the COPY node of
`z` on its one leg `r₀`, the chain of strips of the shore `s` on its stem and its corner `(a → b)`
contract to the deltas `[a = b]` and `[y₁ = y₂]` of the strips; the drawing equals the drawing with
this region and its leg ribbons removed and `b`, the `y₂` merged into `a`, the `y₁`. -/
theorem macroDenote_mergeStem (m : Macro) (wf : m.WellFormed) (s : Bool) (r₀ a b : ℕ) (links : List StripLink)
    (sub : (copyNode T.L [r₀] :: (linkNodes (T.strip s) r₀ links ++
      [cornerNode (T.L.corner s) (linkEnd r₀ links) a b])).Subperm m.2.2)
    (internal : ∀ x ∈ linkLegs r₀ links, (portList (copyNode T.L [r₀] :: (linkNodes (T.strip s) r₀ links ++
      [cornerNode (T.L.corner s) (linkEnd r₀ links) a b]))).count x = 2)
    (nd : (a :: b :: (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1])).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.mergeRegion
      (copyNode T.L [r₀] :: (linkNodes (T.strip s) r₀ links ++ [cornerNode (T.L.corner s) (linkEnd r₀ links) a b]))
      (linkLegs r₀ links) (stemPairs a b links)) := by
  set R := copyNode T.L [r₀] :: (linkNodes (T.strip s) r₀ links ++
    [cornerNode (T.L.corner s) (linkEnd r₀ links) a b]) with hR
  set I := linkLegs r₀ links with hI
  set N := m.2.1.map Prod.fst with hN
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ N := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ N := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have cornerPort : ∀ x ∈ [linkEnd r₀ links,a,b], x ∈ portList R := fun x hx => by
    simp only [hR,portList,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.mem_append]
    right; right; simpa [cornerNode] using hx
  have linkPorts : ∀ l ∈ links, l.1 ∈ portList R ∧ l.2.1 ∈ portList R := fun l hl => by
    have cov := linkNodes_cover (T.strip s) r₀ links
    have m₁ := cov l.1 (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
    have m₂ := cov l.2.1 (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
    constructor <;> simp only [hR,portList,List.flatMap_cons,List.flatMap_append,List.mem_append] <;> right <;> left
    · exact m₁
    · exact m₂
  have r₀Port : r₀ ∈ portList R := by simp [hR,portList,copyNode]
  have legPorts : ∀ x ∈ I, x ∈ portList R := fun x hx => by
    rw [hI,linkLegs_eq_cons_tail] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact r₀Port
    · have := linkNodes_cover (T.strip s) r₀ links x (List.mem_append_right _ hx)
      simp only [hR,portList,List.flatMap_cons,List.flatMap_append,List.mem_append]
      right; left; exact this
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd
  obtain ⟨⟨ab,aI,aY⟩,⟨bI,bY⟩,ndRest⟩ := nd
  obtain ⟨ndI,ndY,-⟩ := List.nodup_append.mp ndRest
  have disIY := nodup_append_disj ndRest
  have Yflat : ∀ l ∈ links, l.1 ∈ links.flatMap (fun l => [l.1,l.2.1]) ∧ l.2.1 ∈ links.flatMap (fun l => [l.1,l.2.1]) :=
    fun l hl => ⟨List.mem_flatMap.mpr ⟨l,hl,by simp⟩,List.mem_flatMap.mpr ⟨l,hl,by simp⟩⟩
  -- the pairs
  have snds : (stemPairs a b links).map Prod.snd = b :: links.map fun l => l.2.1 := by
    simp [stemPairs,Function.comp_def]
  have fsts : (stemPairs a b links).map Prod.fst = a :: links.map fun l => l.1 := by
    simp [stemPairs,Function.comp_def]
  have ndPairs : ((stemPairs a b links).map Prod.fst ++ (stemPairs a b links).map Prod.snd).Nodup := by
    rw [fsts,snds]
    have perm : (a :: (links.map fun l => l.1) ++ b :: links.map fun l => l.2.1).Perm
        (a :: b :: links.flatMap fun l => [l.1,l.2.1]) := by
      rw [List.perm_iff_count]
      intro x
      simp only [List.cons_append,List.count_cons,List.count_append]
      have := count_flatMap_pair links x
      omega
    exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [ab,aY],List.nodup_cons.mpr ⟨bY,ndY⟩⟩)
  obtain ⟨ndF,ndS,-⟩ := List.nodup_append.mp ndPairs
  have disFS := nodup_append_disj ndPairs
  have sndIn : ∀ e ∈ (stemPairs a b links).map Prod.snd, e ∈ N ∧ e ∉ I := by
    intro e he
    rw [snds] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨regionPorts _ (cornerPort _ (by simp)),bI⟩
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
      exact ⟨regionPorts _ (linkPorts l hl).2,fun h => disIY h (Yflat l hl).2 rfl⟩
  have fstIn : ∀ p ∈ stemPairs a b links, p.1 ∈ N ∧ p.1 ∉ I := by
    intro p hp
    have : p.1 ∈ (stemPairs a b links).map Prod.fst := List.mem_map_of_mem hp
    rw [fsts] at this
    rcases List.mem_cons.mp this with h | h
    · rw [h]; exact ⟨regionPorts _ (cornerPort _ (by simp)),aI⟩
    · obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
      rw [← eq]
      exact ⟨regionPorts _ (linkPorts l hl).1,fun h => disIY h (Yflat l hl).1 rfl⟩
  refine macroDenote_mergeRegion T.alphabet m R I (stemPairs a b links) sub wf.names
    (fun x hx => regionPorts x (legPorts x hx)) (fun e he => (sndIn e he).1) ndI ndS
    (fun e he => (sndIn e he).2) (fun p hp h => disFS (List.mem_map_of_mem hp) h rfl) fstIn
    (fun p hp => by
      simp only [stemPairs,List.mem_cons,List.mem_map] at hp
      rcases hp with rfl | ⟨l,hl,rfl⟩
      · rw [wa,wb]
      · exact (cw.2 l hl).1)
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun h => eraseAll_away m wf R sub p.1 (internal p.1 h) v hv (List.mem_map_of_mem hp)⟩) ?_
  intro c valid
  have validOf : ∀ e, e ∈ N → e ∉ I → Valid T.alphabet.dim (macroWord m e) (c e) := by
    intro e he eI
    by_cases hS : e ∈ (stemPairs a b links).map Prod.snd
    · exact valid e (Or.inr hS)
    · exact valid e (Or.inl (List.mem_filter.mpr ⟨he,by simp [eI,hS]⟩))
  have dropCopy : regionValue T.alphabet m.1 (macroWord m) I R c =
      regionValue T.alphabet m.1 (macroWord m) I (linkNodes (T.strip s) r₀ links ++
        [cornerNode (T.L.corner s) (linkEnd r₀ links) a b]) c := by
    unfold regionValue
    refine sumCol_congr T.alphabet.dim (macroWord m) I ndI _ _ c fun c' v' _ => ?_
    have r₀I : r₀ ∈ I := by rw [hI,linkLegs_eq_cons_tail]; exact List.mem_cons_self
    have wr : macroWord m r₀ = [(T.L.strand s,false)] := cw.1 r₀ r₀I
    obtain ⟨x,cx,_⟩ := valid_single T.alphabet.dim (wr ▸ v' r₀ r₀I)
    simp only [hR,List.map_cons,List.prod_cons]
    rw [T.vertexTensor_copy_single m.1 (macroWord m) c' r₀ x cx,one_mul]
  rw [dropCopy,T.stem_region s T.q_nonzero m.1 (macroWord m) a b wa wb links r₀ c
      (by simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or]
          exact ⟨⟨ab,aI,aY⟩,⟨bI,bY⟩,ndRest⟩) cw
      (validOf a (regionPorts _ (cornerPort _ (by simp))) aI) (validOf b (regionPorts _ (cornerPort _ (by simp))) bI)
      (fun l hl => ⟨validOf _ (regionPorts _ (linkPorts l hl).1) (fun h => disIY h (Yflat l hl).1 rfl),
        (cw.2 l hl).1 ▸ validOf _ (regionPorts _ (linkPorts l hl).2) (fun h => disIY h (Yflat l hl).2 rfl)⟩)]
  simp only [deltaProd,stemPairs,List.map_cons,List.prod_cons,List.map_map,Function.comp_def]
  congr 1
  congr 1
  refine List.map_congr_left fun l _ => ?_
  by_cases h : c l.2.1 = c l.1
  · simp [h]
  · simp [h,Ne.symm h]

end ReplayTable

end SymPlGH.Record.Direct
