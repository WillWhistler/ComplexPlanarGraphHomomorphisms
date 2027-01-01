module

public import SymPlGH.Even.Direct.RecordHierarchy
public import SymPlGH.Source.VertexRows

/-!
# The value of a plane network lies in every planar class of its node states

Lemma 14.23 (body fusion: a planar spanning tree gives an ordered tensor and composition expression, and the
remaining old edges are cut and restored by genuine caps, innermost first, each cap joining two adjacent occurrences),
used in Lemma 14.35 (the reading is glued from actual gadgets).

A network on a combinatorial map: every dart carries a port label (`port`), every port label
an edge variable (`edgeOf`), the two darts of an edge carry paired labels on the same variable,
and every vertex (a row of darts in rotation order) carries a state, a function of the
assignment `c : E → I` of the edge variables. The value is the sum over the edge variables
(`edgeSum`, one summation `sumAt e` per edge) of the product of the vertex states.

* `PlanarClass`: a class of states on words of port labels which is local (a state on `w`
  reads only the variables of `w`), contains the scalar `1` on the empty word, and is closed
  under rotation of the word, tensor products (concatenation) and the cap of two adjacent
  paired labels (the summation of their common variable).
* `PlanarElimination.planarClass_value`: **if the map has an elimination and all vertex
  states lie in a planar class, the value lies in it on the empty word.** A contraction of
  an edge between two vertices is the rotation of the first state, the tensor with the
  second and the cap on the two now adjacent ends; a deletion of an adjacent loop is a cap.
* `planarClass_value_of_isPlanar`: the same for every planar map, by
  `PlanarElimination.exists_of_isPlanar`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode
open scoped Classical

section EdgeSum

variable {E I K : Type} [DecidableEq E] [CommRing K] (sumAt : E → (I → K) →ₗ[K] K)

/-- The iterated summation of the listed edge variables, from the assignment `c`. -/
def edgeSum : List E → ((E → I) → K) → (E → I) → K
  | [], F, c => F c
  | e :: es, F, c => sumAt e (fun x => edgeSum es F (Function.update c e x))

/-- The edge sum over a concatenation is an iterated edge sum. -/
theorem edgeSum_append (es fs : List E) (F : (E → I) → K) (c : E → I) :
    edgeSum sumAt (es ++ fs) F c = edgeSum sumAt es (fun c' => edgeSum sumAt fs F c') c := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
      simp only [List.cons_append,edgeSum]
      congr 1
      funext x
      exact ih _

/-- The edge sum over edges with one more edge sums over that edge innermost. -/
theorem edgeSum_last (es : List E) (e : E) (F : (E → I) → K) (c : E → I) :
    edgeSum sumAt (es ++ [e]) F c =
      edgeSum sumAt es (fun c' => sumAt e (fun x => F (Function.update c' e x))) c :=
  edgeSum_append sumAt es [e] F c

/-- Summations of distinct variables commute when every two summations commute. -/
theorem edgeSum_perm
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {es fs : List E} (perm : es.Perm fs) (distinct : es.Nodup) :
    ∀ (F : (E → I) → K) (c : E → I), edgeSum sumAt es F c = edgeSum sumAt fs F c := by
  induction perm with
  | nil => exact fun _ _ => rfl
  | cons e _ ih =>
      intro F c
      simp only [edgeSum]
      congr 1
      funext x
      exact ih (List.nodup_cons.mp distinct).2 _ _
  | swap x y l =>
      intro F c
      have differ : x ≠ y := by
        have := (List.nodup_cons.mp distinct).1
        exact fun eq => this (eq ▸ List.mem_cons_self)
      simp only [edgeSum]
      rw [comm]
      congr 1
      funext a
      congr 1
      funext b
      rw [Function.update_comm differ]
  | trans first _ ih₁ ih₂ =>
      intro F c
      rw [ih₁ distinct,ih₂ (first.nodup_iff.mp distinct)]

end EdgeSum

section Class

variable {E I K Port : Type} [DecidableEq E] [CommRing K] (sumAt : E → (I → K) →ₗ[K] K) (edgeOf : Port → E)
  (Paired : Port → Port → Prop)

/-- A state on a word of port labels reads only the variables of the word. -/
def LocalState (w : List Port) (f : (E → I) → K) : Prop :=
  ∀ c c' : E → I, (∀ p ∈ w, c (edgeOf p) = c' (edgeOf p)) → f c = f c'

/-- **A planar class of states** (Section 14): local, with the scalar `1` on the
empty word, closed under rotation of the word, tensor products and the cap of two adjacent
paired labels, which sums their common variable. -/
structure PlanarClass (A : List Port → ((E → I) → K) → Prop) : Prop where
  isLocal : ∀ w f, A w f → LocalState edgeOf w f
  unit : A [] fun _ => 1
  rotate : ∀ p w f, A (p :: w) f → A (w ++ [p]) f
  tensor : ∀ w w' f g, A w f → A w' g → A (w ++ w') fun c => f c * g c
  cap : ∀ w w' p q f, Paired p q → edgeOf p ∉ (w ++ w').map edgeOf → A (w ++ p :: q :: w') f →
    A (w ++ w') fun c => sumAt (edgeOf p) fun x => f (Function.update c (edgeOf p) x)

variable {sumAt edgeOf Paired} {A : List Port → ((E → I) → K) → Prop}

/-- A planar class is closed under rotating rows. -/
theorem PlanarClass.rotated (cls : PlanarClass sumAt edgeOf Paired A) {α : Type} (port : α → Port)
    {row row' : List α} {f : (E → I) → K} (member : A (row.map port) f) (rotated : row ~r row') :
    A (row'.map port) f := by
  obtain ⟨n,rfl⟩ := rotated
  induction n generalizing row with
  | zero => simpa using member
  | succ n ih =>
      rcases row with _ | ⟨a,w⟩
      · simpa using member
      · rw [List.rotate_cons_succ]
        apply ih
        simpa using cls.rotate (port a) (w.map port) f (by simpa using member)

/-- A planar class contains the product of the node states of the net. -/
theorem PlanarClass.prod (cls : PlanarClass sumAt edgeOf Paired A) {β : Type}
    (net : List (β × ((E → I) → K))) (members : ∀ p ∈ net, A [] p.2) :
    A [] fun c => (net.map fun p => p.2 c).prod := by
  induction net with
  | nil => simpa using cls.unit
  | cons p net ih =>
      have both := cls.tensor [] [] p.2 _ (members p List.mem_cons_self)
        (ih fun q hq => members q (List.mem_cons_of_mem p hq))
      simpa using both

end Class

section Network

variable {E I K Port : Type} [DecidableEq E] [CommRing K] {sumAt : E → (I → K) →ₗ[K] K} {edgeOf : Port → E}
  {Paired : Port → Port → Prop} {A : List Port → ((E → I) → K) → Prop}

private theorem net_extract {α : Type} [DecidableEq α] {rot : α → α} {S : Type} {net : List (List α × S)}
    (hr : VertexRows rot (net.map Prod.fst)) (d : α) :
    ∃ p rest, net.Perm (p :: rest) ∧ d ∈ p.1 := by
  obtain ⟨row,hrow,hd⟩ := List.mem_flatten.mp (hr.covers d)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrow
  exact ⟨p,net.erase p,List.perm_cons_erase hp,hd⟩

private theorem zip_fst {α β S : Type} (raw : List (List α)) (net : List (β × S))
    (length : raw.length = net.length) :
    (List.zipWith (fun r p => (r,p.2)) raw net).map Prod.fst = raw := by
  induction raw generalizing net with
  | nil => rfl
  | cons r raw ih =>
      rcases net with _ | ⟨p,net⟩
      · simp at length
      · simp only [List.zipWith_cons_cons,List.map_cons,List.cons.injEq,true_and]
        exact ih net (by simpa using length)

private theorem zip_states {α β S T : Type} (raw : List (List α)) (net : List (β × S)) (read : S → T) :
    (List.zipWith (fun r p => (r,p.2)) raw net).map (fun q => read q.2) =
      (net.take raw.length).map (fun p => read p.2) := by
  induction raw generalizing net with
  | nil => simp
  | cons r raw ih =>
      rcases net with _ | ⟨p,net⟩
      · simp
      · simp [ih]

private theorem zip_mem {α β S : Type} (embed : α → β) (raw : List (List α)) (net : List (List β × S))
    (same : raw.map (List.map embed) = net.map Prod.fst) :
    ∀ q ∈ List.zipWith (fun r p => (r,p.2)) raw net, ∃ p ∈ net, q.1.map embed = p.1 ∧ q.2 = p.2 := by
  induction raw generalizing net with
  | nil => simp
  | cons r raw ih =>
      rcases net with _ | ⟨p,net⟩
      · simp at same
      · simp only [List.map_cons,List.cons.injEq] at same
        intro q hq
        simp only [List.zipWith_cons_cons,List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ⟨p,List.mem_cons_self,same.1,rfl⟩
        · obtain ⟨p',hp',h⟩ := ih net same.2 q hq
          exact ⟨p',List.mem_cons_of_mem p hp',h⟩

private theorem ne_of_nodup_append {α : Type} {L R : List α} {x y : α} (h : (L ++ R).Nodup) (hx : x ∈ L)
    (hy : y ∈ R) : x ≠ y := by
  rintro rfl
  exact List.disjoint_of_nodup_append h hx hy

omit [DecidableEq E] in
/-- Summing a variable that the rest of the product does not read. -/
private theorem sumAt_mul_const (sumAt : E → (I → K) →ₗ[K] K) (e : E) (g : I → K) (R : K) :
    sumAt e (fun x => g x * R) = sumAt e g * R := by
  have : (fun x => g x * R) = R • g := by
    funext x
    simp [mul_comm]
  rw [this,LinearMap.map_smul,smul_eq_mul,mul_comm]

/-- The states of the rows other than the two ends of the edge `e` do not read `e`. -/
private theorem rest_update {α : Type} (port : α → Port) (net : List (List α × ((E → I) → K)))
    (cls : PlanarClass sumAt edgeOf Paired A) (members : ∀ p ∈ net, A (p.1.map port) p.2) (e : E)
    (away : ∀ p ∈ net, ∀ a ∈ p.1, edgeOf (port a) ≠ e) (c : E → I) (x : I) :
    (net.map fun p => p.2 (Function.update c e x)).prod = (net.map fun p => p.2 c).prod := by
  congr 1
  refine List.map_congr_left fun p hp => ?_
  refine cls.isLocal _ _ (members p hp) _ _ fun l hl => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  exact Function.update_of_ne (away p hp a ha) _ _

variable (sumAt edgeOf Paired)

/-- The hypotheses of a network on a map: paired labels on the two darts of an edge, one
variable per edge. -/
structure NetworkLabels (code : MapCode) (port : Fin code.dartCount → Port) : Prop where
  paired : ∀ a, Paired (port a) (port (code.pairing a))
  sameEdge : ∀ a, edgeOf (port (code.pairing a)) = edgeOf (port a)
  unique : ∀ a b, edgeOf (port a) = edgeOf (port b) → b = a ∨ b = code.pairing a

variable {sumAt edgeOf Paired}

omit [DecidableEq E] in
private theorem labels_embed {code small : MapCode} {port : Fin code.dartCount → Port}
    (labels : NetworkLabels edgeOf Paired code port) (embed : Fin small.dartCount ↪ Fin code.dartCount)
    (pairs : ∀ a, embed (small.pairing a) = code.pairing (embed a)) :
    NetworkLabels edgeOf Paired small (port ∘ embed) where
  paired a := by
    simp only [Function.comp_apply,pairs]
    exact labels.paired _
  sameEdge a := by
    simp only [Function.comp_apply,pairs]
    exact labels.sameEdge _
  unique a b same := by
    rcases labels.unique (embed a) (embed b) same with h | h
    · exact Or.inl (embed.injective h)
    · right
      apply embed.injective
      rw [pairs,h]

variable (sumAt edgeOf Paired) in
/-- The statement proved by induction on the elimination. -/
private def ValueStatement (code : MapCode) : Prop :=
  ∀ (port : Fin code.dartCount → Port), NetworkLabels edgeOf Paired code port →
    ∀ (net : List (List (Fin code.dartCount) × ((E → I) → K))), VertexRows code.rotation (net.map Prod.fst) →
      (∀ p ∈ net, A (p.1.map port) p.2) →
      ∀ (es : List E), es.Nodup → (∀ e, e ∈ es ↔ ∃ a, edgeOf (port a) = e) →
        A [] fun c => edgeSum sumAt es (fun c' => (net.map fun p => p.2 c').prod) c

private theorem value_empty (cls : PlanarClass sumAt edgeOf Paired A) {code : MapCode} (noDarts : code.dartCount = 0) :
    ValueStatement sumAt edgeOf Paired (A := A) code := by
  intro port _ net _ members es _ cover
  have none : ∀ a : Fin code.dartCount, False := fun a => absurd a.isLt (by omega)
  have esNil : es = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => by
    obtain ⟨a,_⟩ := (cover e).mp he
    exact none a
  subst esNil
  refine cls.prod net fun p hp => ?_
  have empty : p.1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ => none a
  simpa [empty] using members p hp

private theorem value_contract (cls : PlanarClass sumAt edgeOf Paired A)
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {code : MapCode} (well : code.WellFormed) (dart : Fin code.dartCount)
    (distinct : ¬(code.rotationPermutation well).SameCycle dart (code.pairing dart))
    (ih : ValueStatement sumAt edgeOf Paired (A := A) (code.contractEdge well dart)) :
    ValueStatement sumAt edgeOf Paired (A := A) code := by
  intro port labels net hr members es esDistinct cover
  let pd := code.pairing dart
  let e := edgeOf (port dart)
  obtain ⟨p₁,net₁,perm₁,in₁⟩ := net_extract hr dart
  have hr₁ := hr.perm (perm₁.map Prod.fst)
  have hr₁' : VertexRows (code.rotationPermutation well) ((p₁ :: net₁).map Prod.fst) := hr₁
  have pdIn : pd ∈ (net₁.map Prod.fst).flatten := by
    have cov := hr₁.covers pd
    simp only [List.map_cons,List.flatten_cons,List.mem_append] at cov
    exact cov.resolve_left fun h => distinct (sameCycle_of_mem_vertexRow hr₁' List.mem_cons_self in₁ h)
  obtain ⟨row₂,hrow₂,in₂⟩ := List.mem_flatten.mp pdIn
  obtain ⟨p₂,hp₂,rfl⟩ := List.mem_map.mp hrow₂
  have perm₂ : net₁.Perm (p₂ :: net₁.erase p₂) := List.perm_cons_erase hp₂
  set net₂ := net₁.erase p₂
  obtain ⟨left,rot₁⟩ := VertexRows.rotate_to_first in₁
  obtain ⟨right,rot₂⟩ := VertexRows.rotate_to_first in₂
  have perm : net.Perm (p₁ :: p₂ :: net₂) := perm₁.trans (perm₂.cons p₁)
  have hr₃ : VertexRows code.rotation ((dart :: left) :: (pd :: right) :: net₂.map Prod.fst) := by
    have h := hr.perm (perm.map Prod.fst)
    simp only [List.map_cons] at h
    exact (h.rotate_head rot₁).rotate_second rot₂
  have mem₁ : A ((dart :: left).map port) p₁.2 :=
    cls.rotated port (members p₁ (perm.symm.subset List.mem_cons_self)) rot₁
  have mem₂ : A ((pd :: right).map port) p₂.2 :=
    cls.rotated port (members p₂ (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))) rot₂
  have memRest : ∀ p ∈ net₂, A (p.1.map port) p.2 := fun p hp =>
    members p (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  -- the fused state
  let h : (E → I) → K := fun c => sumAt e fun x => p₁.2 (Function.update c e x) * p₂.2 (Function.update c e x)
  have mem_h : A ((left ++ right).map port) h := by
    have r := cls.rotate (port dart) (left.map port) p₁.2 (by simpa using mem₁)
    have t := cls.tensor _ _ _ _ r (by simpa using mem₂)
    have nd : ((dart :: left) ++ ((pd :: right) ++ (net₂.map Prod.fst).flatten)).Nodup := by
      have h := hr₃.nodup
      rw [List.flatten_cons,List.flatten_cons] at h
      exact h
    have fresh : edgeOf (port dart) ∉ (left.map port ++ right.map port).map edgeOf := by
      simp only [List.map_append,List.map_map,List.mem_append,List.mem_map,Function.comp_apply]
      rintro (⟨a,ha,same⟩ | ⟨a,ha,same⟩) <;> rcases labels.unique dart a same.symm with rfl | rfl
      · exact (List.nodup_cons.mp nd).1 (List.mem_append_left _ ha)
      · exact ne_of_nodup_append nd (List.mem_cons_of_mem _ ha) List.mem_cons_self rfl
      · exact ne_of_nodup_append nd List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) rfl
      · exact (List.nodup_cons.mp (List.Nodup.of_append_right nd)).1 (List.mem_append_left _ ha)
    have c := cls.cap (left.map port) (right.map port) (port dart) (port pd) _ (labels.paired dart) fresh
      (by simpa using t)
    simpa using c
  -- the darts of the other rows are not on the edge `e`
  have nodup₃ := hr₃.nodup
  rw [List.flatten_cons,List.flatten_cons] at nodup₃
  have away : ∀ p ∈ net₂, ∀ a ∈ p.1, edgeOf (port a) ≠ e := by
    intro p hp a ha same
    have inRest : a ∈ (net₂.map Prod.fst).flatten := List.mem_flatten.mpr ⟨p.1,List.mem_map_of_mem hp,ha⟩
    rcases labels.unique dart a same.symm with rfl | rfl
    · exact ne_of_nodup_append nodup₃ List.mem_cons_self (List.mem_append_right _ inRest) rfl
    · exact ne_of_nodup_append (List.Nodup.of_append_right nodup₃) List.mem_cons_self inRest rfl
  -- the smaller map
  obtain ⟨raw,hraw,hrRaw⟩ := contractEdge_vertexRows code well dart hr₃
  rcases raw with _ | ⟨r₀,rawRest⟩
  · simp at hraw
  simp only [List.map_cons,List.cons.injEq] at hraw
  have lengths : rawRest.length = net₂.length := by
    simpa using congrArg List.length hraw.2
  let embed := code.contractEdgeDart well dart
  let net' := (r₀,h) :: List.zipWith (fun r p => (r,p.2)) rawRest net₂
  have rows' : net'.map Prod.fst = r₀ :: rawRest := by
    simp only [net',List.map_cons,zip_fst rawRest net₂ lengths]
  have labels' := labels_embed labels embed (code.contractEdge_pairing well dart)
  have members' : ∀ p ∈ net', A (p.1.map (port ∘ embed)) p.2 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [← List.map_map,hraw.1]
      exact mem_h
    · obtain ⟨p,hp,sameRow,sameState⟩ := zip_mem embed rawRest net₂ hraw.2 q hq
      rw [← List.map_map,sameRow,sameState]
      exact memRest p hp
  have eIn : e ∈ es := (cover e).mpr ⟨dart,rfl⟩
  have es' : (es.erase e).Nodup := esDistinct.erase e
  have cover' : ∀ e', e' ∈ es.erase e ↔ ∃ a, edgeOf ((port ∘ embed) a) = e' := by
    intro e'
    rw [esDistinct.mem_erase_iff,cover e']
    constructor
    · rintro ⟨ne,a,rfl⟩
      have survives : a ≠ dart ∧ a ≠ code.pairing dart := by
        constructor
        · rintro rfl; exact ne rfl
        · rintro rfl; exact ne (labels.sameEdge dart)
      obtain ⟨b,hb⟩ := (code.mem_range_contractEdgeDart well dart a).mpr survives
      exact ⟨b,by simp [embed,hb]⟩
    · rintro ⟨b,rfl⟩
      refine ⟨fun same => ?_,embed b,rfl⟩
      have inRange := (code.mem_range_contractEdgeDart well dart (embed b)).mp ⟨b,rfl⟩
      rcases labels.unique dart (embed b) same.symm with h | h
      · exact inRange.1 h
      · exact inRange.2 h
  have step := ih (port ∘ embed) labels' net' (rows' ▸ hrRaw) members' (es.erase e) es' cover'
  convert step using 2 with c
  have toLast : es.Perm (es.erase e ++ [e]) := (List.perm_cons_erase eIn).trans (List.perm_append_singleton _ _).symm
  rw [edgeSum_perm sumAt comm toLast esDistinct,edgeSum_last]
  congr 1
  funext c'
  have prodPerm : ∀ c'' : E → I, (net.map fun p => p.2 c'').prod =
      p₁.2 c'' * (p₂.2 c'' * (net₂.map fun p => p.2 c'').prod) := by
    intro c''
    rw [(perm.map fun p => p.2 c'').prod_eq]
    simp
  simp only [prodPerm,rest_update port net₂ cls memRest e away c']
  have regroup : (fun x => p₁.2 (Function.update c' e x) * (p₂.2 (Function.update c' e x) *
      (net₂.map fun p => p.2 c').prod)) =
      fun x => (p₁.2 (Function.update c' e x) * p₂.2 (Function.update c' e x)) * (net₂.map fun p => p.2 c').prod := by
    funext x
    ring
  rw [regroup,sumAt_mul_const sumAt e _ _]
  simp only [net',List.map_cons,List.prod_cons]
  rw [zip_states rawRest net₂ (fun s => s c'),lengths,List.take_length]

private theorem value_cap (cls : PlanarClass sumAt edgeOf Paired A)
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {code : MapCode} (well : code.WellFormed) (dart : Fin code.dartCount)
    (adjacent : code.rotation dart = code.pairing dart)
    (ih : ValueStatement sumAt edgeOf Paired (A := A) (code.deleteEdge well dart)) :
    ValueStatement sumAt edgeOf Paired (A := A) code := by
  intro port labels net hr members es esDistinct cover
  let pd := code.pairing dart
  let e := edgeOf (port dart)
  obtain ⟨p₁,net₂,perm,in₁⟩ := net_extract hr dart
  obtain ⟨tail,rot₁⟩ := VertexRows.rotate_to_first in₁
  have hr₁ : VertexRows code.rotation ((dart :: tail) :: net₂.map Prod.fst) := by
    have h := hr.perm (perm.map Prod.fst)
    simp only [List.map_cons] at h
    exact h.rotate_head rot₁
  have follows := hr₁.follows (dart :: tail) List.mem_cons_self dart List.mem_cons_self
  rcases tail with _ | ⟨b,after⟩
  · simp only [List.formPerm_singleton,Equiv.Perm.coe_one,id_eq] at follows
    exact absurd (adjacent ▸ follows).symm (well.2.2 dart)
  have bIs : b = pd := by
    have nd := (List.nodup_flatten.mp hr₁.nodup).1 _ List.mem_cons_self
    rw [List.formPerm_apply_head dart b after nd] at follows
    exact follows.trans adjacent
  subst bIs
  have mem₁ : A ((dart :: pd :: after).map port) p₁.2 :=
    cls.rotated port (members p₁ (perm.symm.subset List.mem_cons_self)) rot₁
  have memRest : ∀ p ∈ net₂, A (p.1.map port) p.2 := fun p hp =>
    members p (perm.symm.subset (List.mem_cons_of_mem _ hp))
  let h : (E → I) → K := fun c => sumAt e fun x => p₁.2 (Function.update c e x)
  have mem_h : A (after.map port) h := by
    have nd : (dart :: pd :: after).Nodup := (List.nodup_flatten.mp hr₁.nodup).1 _ List.mem_cons_self
    have fresh : edgeOf (port dart) ∉ ([] ++ after.map port).map edgeOf := by
      simp only [List.nil_append,List.map_map,List.mem_map,Function.comp_apply]
      rintro ⟨a,ha,same⟩
      rcases labels.unique dart a same.symm with rfl | rfl
      · exact (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem _ ha)
      · exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 ha
    have c := cls.cap [] (after.map port) (port dart) (port pd) _ (labels.paired dart) fresh (by simpa using mem₁)
    simpa using c
  have nodup₁ := hr₁.nodup
  rw [List.flatten_cons] at nodup₁
  have away : ∀ p ∈ net₂, ∀ a ∈ p.1, edgeOf (port a) ≠ e := by
    intro p hp a ha same
    have inRest : a ∈ (net₂.map Prod.fst).flatten := List.mem_flatten.mpr ⟨p.1,List.mem_map_of_mem hp,ha⟩
    rcases labels.unique dart a same.symm with rfl | rfl
    · exact ne_of_nodup_append nodup₁ List.mem_cons_self inRest rfl
    · exact ne_of_nodup_append nodup₁ (List.mem_cons_of_mem _ List.mem_cons_self) inRest rfl
  obtain ⟨raw,hraw,hrRaw⟩ := deleteLoop_vertexRows code well dart (between := []) (after := after) hr₁
  rcases raw with _ | ⟨r₀,rawRest⟩
  · simp at hraw
  simp only [List.map_cons,List.cons.injEq,List.nil_append] at hraw
  have lengths : rawRest.length = net₂.length := by
    simpa using congrArg List.length hraw.2
  let embed := code.deleteEdgeDart well dart
  let net' := (r₀,h) :: List.zipWith (fun r p => (r,p.2)) rawRest net₂
  have rows' : net'.map Prod.fst = r₀ :: rawRest := by
    simp only [net',List.map_cons,zip_fst rawRest net₂ lengths]
  have labels' := labels_embed labels embed (code.deleteEdge_pairing well dart)
  have members' : ∀ p ∈ net', A (p.1.map (port ∘ embed)) p.2 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [← List.map_map,hraw.1]
      exact mem_h
    · obtain ⟨p,hp,sameRow,sameState⟩ := zip_mem embed rawRest net₂ hraw.2 q hq
      rw [← List.map_map,sameRow,sameState]
      exact memRest p hp
  have eIn : e ∈ es := (cover e).mpr ⟨dart,rfl⟩
  have es' : (es.erase e).Nodup := esDistinct.erase e
  have cover' : ∀ e', e' ∈ es.erase e ↔ ∃ a, edgeOf ((port ∘ embed) a) = e' := by
    intro e'
    rw [esDistinct.mem_erase_iff,cover e']
    constructor
    · rintro ⟨ne,a,rfl⟩
      have survives : a ≠ dart ∧ a ≠ code.pairing dart := by
        constructor
        · rintro rfl; exact ne rfl
        · rintro rfl; exact ne (labels.sameEdge dart)
      obtain ⟨b,hb⟩ := (code.mem_range_deleteEdgeDart well dart a).mpr survives
      exact ⟨b,by simp [embed,hb]⟩
    · rintro ⟨b,rfl⟩
      refine ⟨fun same => ?_,embed b,rfl⟩
      have inRange := (code.mem_range_deleteEdgeDart well dart (embed b)).mp ⟨b,rfl⟩
      rcases labels.unique dart (embed b) same.symm with h | h
      · exact inRange.1 h
      · exact inRange.2 h
  have step := ih (port ∘ embed) labels' net' (rows' ▸ hrRaw) members' (es.erase e) es' cover'
  convert step using 2 with c
  have toLast : es.Perm (es.erase e ++ [e]) := (List.perm_cons_erase eIn).trans (List.perm_append_singleton _ _).symm
  rw [edgeSum_perm sumAt comm toLast esDistinct,edgeSum_last]
  congr 1
  funext c'
  have prodPerm : ∀ c'' : E → I, (net.map fun p => p.2 c'').prod =
      p₁.2 c'' * (net₂.map fun p => p.2 c'').prod := by
    intro c''
    rw [(perm.map fun p => p.2 c'').prod_eq]
    simp
  simp only [prodPerm,rest_update port net₂ cls memRest e away c']
  rw [sumAt_mul_const sumAt e _ _]
  simp only [net',List.map_cons,List.prod_cons]
  rw [zip_states rawRest net₂ (fun s => s c'),lengths,List.take_length]

private theorem value_statement (cls : PlanarClass sumAt edgeOf Paired A)
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {code : MapCode} (elim : PlanarElimination code) : ValueStatement sumAt edgeOf Paired (A := A) code := by
  induction elim with
  | empty noDarts => exact value_empty cls noDarts
  | contract well dart distinct _ ih => exact value_contract cls comm well dart distinct ih
  | cap well dart adjacent _ ih => exact value_cap cls comm well dart adjacent ih

variable (sumAt edgeOf Paired) in
/-- **The value of a plane network lies in every planar class of its node states**
(Section 14): along an elimination, a contraction of an edge between two rows is the rotation
of the first state, its tensor with the second and the cap on the two adjacent ends of the
edge; a deletion of an adjacent loop is a cap; the summation of an edge variable moves past
the states of the other rows, which do not read it. -/
theorem PlanarElimination.planarClass_value (cls : PlanarClass sumAt edgeOf Paired A)
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {code : MapCode} (elim : PlanarElimination code) (port : Fin code.dartCount → Port)
    (labels : NetworkLabels edgeOf Paired code port)
    (net : List (List (Fin code.dartCount) × ((E → I) → K)))
    (rows : VertexRows code.rotation (net.map Prod.fst)) (members : ∀ p ∈ net, A (p.1.map port) p.2)
    (es : List E) (distinct : es.Nodup) (cover : ∀ e, e ∈ es ↔ ∃ a, edgeOf (port a) = e) :
    A [] fun c => edgeSum sumAt es (fun c' => (net.map fun p => p.2 c').prod) c := by
  exact value_statement cls comm elim port labels net rows members es distinct cover

variable (sumAt edgeOf Paired) in
/-- **The value of a plane network lies in every planar class of its node states**, for every
componentwise planar map. -/
theorem planarClass_value_of_isPlanar (cls : PlanarClass sumAt edgeOf Paired A)
    (comm : ∀ (e e' : E) (g : I → I → K), sumAt e (fun a => sumAt e' (fun b => g a b)) =
      sumAt e' (fun b => sumAt e (fun a => g a b)))
    {code : MapCode} (plane : code.IsPlanar) (port : Fin code.dartCount → Port)
    (labels : NetworkLabels edgeOf Paired code port)
    (net : List (List (Fin code.dartCount) × ((E → I) → K)))
    (rows : VertexRows code.rotation (net.map Prod.fst)) (members : ∀ p ∈ net, A (p.1.map port) p.2)
    (es : List E) (distinct : es.Nodup) (cover : ∀ e, e ∈ es ↔ ∃ a, edgeOf (port a) = e) :
    A [] fun c => edgeSum sumAt es (fun c' => (net.map fun p => p.2 c').prod) c :=
  let ⟨elim⟩ := PlanarElimination.exists_of_isPlanar plane
  PlanarElimination.planarClass_value sumAt edgeOf Paired cls comm elim port labels net rows members es distinct cover

end Network

end SymPlGH.Record.Direct
