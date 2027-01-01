module

public import PlanarHom.NoncrossingBouquetErase
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Order.Fin.Basic

/-!
# Noncrossing port positions of a dart word

The contour excludes alternating occurrences before the boundary is
numbered. In a duplicate-free dart word this excludes alternation
of the edge labels. The exclusion survives relabelling either dart
of an occurrence and restricting the edge type to the residual ones.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph.Kasteleyn

variable {E : Type}

/-- No two distinct occurrences alternate in the edge-label word. -/
def NoAlternatingEdgeLabels (word : List (Dart E)) : Prop :=
  ∀ e f : E, e ≠ f → ¬ [e,f,e,f].Sublist (word.map Prod.fst)

/-- In a duplicate-free word, two selected darts of one occurrence
must be its two opposite darts. Thus the actual dart exclusion also
excludes alternating edge labels. -/
theorem noAlternatingEdgeLabels_of_noAlternatingDarts
    (word : List (Dart E)) (nodup : word.Nodup)
    (noDarts : ∀ a b : Dart E, a.1 ≠ b.1 →
      ¬ [a,b,(a.1,!a.2),(b.1,!b.2)].Sublist word) :
    NoAlternatingEdgeLabels word := by
  classical
  intro e f different alternating
  obtain ⟨picked,sub,labels⟩ := List.sublist_map_iff.mp alternating
  have length : picked.length = 4 := by simpa using (congrArg List.length labels).symm
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp length
  have reads : a.1 = e ∧ b.1 = f ∧ c.1 = e ∧ d.1 = f := by
    simpa only [List.map_cons,List.map_nil,List.cons.injEq,and_true] using labels.symm
  have distinct : ([a,b,c,d] : List (Dart E)).Nodup := List.Nodup.sublist sub nodup
  have ca : c ≠ a := fun same => (List.nodup_cons.mp distinct).1 (by simp [same])
  have db : d ≠ b := fun same =>
    (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (by simp [same])
  have cRead : c = (a.1,!a.2) :=
    (PlanarHom.NoncrossingBouquet.dart_eq_or_reverse a c
      (reads.2.2.1.trans reads.1.symm)).resolve_left ca
  have dRead : d = (b.1,!b.2) :=
    (PlanarHom.NoncrossingBouquet.dart_eq_or_reverse b d
      (reads.2.2.2.trans reads.2.1.symm)).resolve_left db
  exact noDarts a b (fun same => different (reads.1.symm.trans (same.trans reads.2.1)))
    (by simpa only [cRead,dRead] using sub)

/-- Mapping a dart word by an edge-preserving change of dart labels
leaves its edge-label word exactly unchanged. -/
theorem NoAlternatingEdgeLabels.map {word : List (Dart E)}
    (h : NoAlternatingEdgeLabels word) (rename : Dart E → Dart E)
    (edge : ∀ a, (rename a).1 = a.1) :
    NoAlternatingEdgeLabels (word.map rename) := by
  have labels : (word.map rename).map Prod.fst = word.map Prod.fst := by
    rw [List.map_map,show Prod.fst ∘ rename = Prod.fst from funext edge]
  intro e f different
  rw [labels]
  exact h e f different

private theorem four_sublist_of_idxOf_lt {A : Type} [BEq A] [LawfulBEq A]
    (word : List A) {a b c d : A} (ha : a ∈ word) (hb : b ∈ word) (hc : c ∈ word) (hd : d ∈ word)
    (ab : word.idxOf a < word.idxOf b) (bc : word.idxOf b < word.idxOf c)
    (cd : word.idxOf c < word.idxOf d) : [a,b,c,d].Sublist word := by
  let position (x : A) (mem : x ∈ word) : Fin word.length := ⟨word.idxOf x,List.idxOf_lt_length_iff.mpr mem⟩
  let select : Fin 4 → Fin word.length := ![position a ha,position b hb,position c hc,position d hd]
  have increasing : StrictMono select := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  refine ⟨OrderEmbedding.ofStrictMono select increasing,?_⟩
  intro i
  fin_cases i <;> exact (List.getElem_idxOf _).symm

variable [DecidableEq E]

/-- A complete paired word with no alternating edge labels has
noncrossing pairs at the actual `idxOf` positions. -/
theorem portNoncrossing_of_noAlternatingEdgeLabels
    (word : List (Dart E)) (full : ∀ a, a ∈ word) (noAlt : NoAlternatingEdgeLabels word) :
    ∀ e f : E, e ≠ f →
      PortNoncrossing (word.idxOf (e,true)) (word.idxOf (e,false))
        (word.idxOf (f,true)) (word.idxOf (f,false)) := by
  let p (e : E) (s : Bool) := word.idxOf (e,s)
  have unique {a b : Dart E} (same : word.idxOf a = word.idxOf b) : a = b :=
    (List.idxOf_inj (full a)).mp same
  have ordered (e : E) : ∃ s : Bool, p e s < p e (!s) := by
    have different : p e false ≠ p e true := fun same => by
      have flag := congrArg Prod.snd (unique same)
      cases flag
    rcases lt_or_gt_of_ne different with before | after
    · exact ⟨false,before⟩
    · exact ⟨true,after⟩
  have noInterleave (e f : E) (different : e ≠ f) (s t : Bool) :
      ¬ (p e s < p f t ∧ p f t < p e (!s) ∧ p e (!s) < p f (!t)) := by
    rintro ⟨ab,bc,cd⟩
    have selected := four_sublist_of_idxOf_lt word
      (full (e,s)) (full (f,t)) (full (e,!s)) (full (f,!t)) ab bc cd
    exact noAlt e f different (selected.map Prod.fst)
  intro e f different
  obtain ⟨s,he⟩ := ordered e
  obtain ⟨t,hf⟩ := ordered f
  have separate (i j : Bool) : p e i ≠ p f j :=
    fun same => different (congrArg Prod.fst (unique same))
  have firstDistinct := separate s t
  have firstLastDistinct := separate s (!t)
  have lastFirstDistinct := separate (!s) t
  have lastDistinct := separate (!s) (!t)
  have forward := noInterleave e f different s t
  have backward := noInterleave f e different.symm t s
  have disjoint : PortNoncrossing (p e s) (p e (!s)) (p f t) (p f (!t)) := by
    simp only [PortNoncrossing,min_eq_left he.le,max_eq_right he.le,
      min_eq_left hf.le,max_eq_right hf.le]
    omega
  cases s <;> cases t
  · exact disjoint.swap_left.swap_right
  · exact disjoint.swap_left
  · exact disjoint.swap_right
  · exact disjoint

/-- Give each dart its residual occurrence type, preserving the
original word by projection and obtaining the exact typed positions. -/
theorem exists_noncrossingResidualWord
    (keep : E → Prop) (word : List (Dart E)) (nodup : word.Nodup)
    (present : ∀ a, a ∈ word ↔ keep a.1) (noAlt : NoAlternatingEdgeLabels word) :
    letI : BEq {e : E // keep e} := instBEqOfDecidableEq
    ∃ ports : List (Dart {e : E // keep e}),
      ports.map (fun a => (a.1.val,a.2)) = word ∧ ports.Nodup ∧ (∀ a, a ∈ ports) ∧
      ∀ e f : {e : E // keep e}, e ≠ f →
        PortNoncrossing (ports.idxOf (e,true)) (ports.idxOf (e,false))
          (ports.idxOf (f,true)) (ports.idxOf (f,false)) := by
  let lift (a : Dart {e : E // keep e}) : Dart E := (a.1.val,a.2)
  let ports : List (Dart {e : E // keep e}) :=
    word.attach.map (fun a => (⟨a.val.1,(present a.val).mp a.property⟩,a.val.2))
  have projection : ports.map lift = word := by
    simp only [ports,lift,List.map_map,Function.comp_def,Prod.mk.eta,List.attach_map_subtype_val]
  have injective : Function.Injective lift := fun a b same =>
    Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun d : Dart E => d.2) same)
  have full (a : Dart {e : E // keep e}) : a ∈ ports := by
    have mem : lift a ∈ ports.map lift := by
      rw [projection]
      exact (present _).mpr a.1.property
    obtain ⟨b,hb,equal⟩ := List.mem_map.mp mem
    exact (injective equal) ▸ hb
  have retained : NoAlternatingEdgeLabels ports := by
    intro e f different alternating
    have original := alternating.map Subtype.val
    have projected : (ports.map Prod.fst).map Subtype.val = word.map Prod.fst := by
      calc
        _ = ports.map (Subtype.val ∘ Prod.fst) := by simp only [List.map_map]
        _ = (ports.map lift).map Prod.fst := by simp only [List.map_map]; rfl
        _ = _ := congrArg (List.map Prod.fst) projection
    rw [projected] at original
    exact noAlt e.val f.val (fun same => different (Subtype.ext same)) original
  exact ⟨ports,projection,List.Nodup.of_map lift (projection.symm ▸ nodup),
    full,portNoncrossing_of_noAlternatingEdgeLabels ports full retained⟩

/-- Transport an actual nonalternating dart word along an
occurrence-preserving equivalence, then type the residual ports. -/
theorem exists_noncrossingResidualWord_of_dartEquiv
    (keep : E → Prop) (word : List (Dart E)) (nodup : word.Nodup)
    (present : ∀ a, a ∈ word ↔ keep a.1)
    (noDarts : ∀ a b : Dart E, a.1 ≠ b.1 →
      ¬ [a,b,(a.1,!a.2),(b.1,!b.2)].Sublist word)
    (rename : Equiv.Perm (Dart E)) (edge : ∀ a, (rename a).1 = a.1) :
    letI : BEq {e : E // keep e} := instBEqOfDecidableEq
    ∃ ports : List (Dart {e : E // keep e}),
      ports.map (fun a => (a.1.val,a.2)) = word.map rename ∧ ports.Nodup ∧ (∀ a, a ∈ ports) ∧
      ∀ e f : {e : E // keep e}, e ≠ f →
        PortNoncrossing (ports.idxOf (e,true)) (ports.idxOf (e,false))
          (ports.idxOf (f,true)) (ports.idxOf (f,false)) := by
  have moved (a : Dart E) : a ∈ word.map rename ↔ keep a.1 := by
    rw [List.mem_map]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [edge]
      exact (present b).mp hb
    · intro ha
      have same := edge (rename.symm a)
      rw [Equiv.apply_symm_apply] at same
      exact ⟨rename.symm a,(present _).mpr (same ▸ ha),rename.apply_symm_apply a⟩
  exact exists_noncrossingResidualWord keep (word.map rename) (nodup.map rename.injective) moved
    ((noAlternatingEdgeLabels_of_noAlternatingDarts word nodup noDarts).map rename edge)

end SymPlGH
