module

public import SymPlGH.Problem.Qrim.QrimIncidence

/-!
# Exact value of the cyclic Q tests

Each consecutive contact, including the closing one, contributes
one original Q-equality entry. At a connected mixed input the
product groups assignments by their common opposite code label.
All original return entries and unary marks are retained in each
summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped Classical BigOperators

variable {V E C Q K : Type*} [CommSemiring K]

def closeQrim (first : V) : V → List V → List (V × V)
  | last,[] => [(last,first)]
  | current,next::rest => (current,next) :: closeQrim first next rest

/-- Ordered consecutive contacts, with one closing edge. An empty
rim has no edge, and a single contact has its unit loop. -/
def qRimEdges : List V → List (V × V)
  | [] => []
  | first::rest => closeQrim first first rest

private theorem closeQrim_product (tag : V → Q) (first current : V) (rest : List V) :
    ((closeQrim first current rest).map (fun e => if tag e.1 = tag e.2 then (1 : K) else 0)).prod =
      if tag current = tag first ∧ ∀ x ∈ rest, tag x = tag first then 1 else 0 := by
  induction rest generalizing current with
  | nil => simp [closeQrim]
  | cons next tail ih =>
    simp only [closeQrim,List.map_cons,List.prod_cons,ih,List.forall_mem_cons]
    by_cases matchNext : tag next = tag first
    · rw [matchNext]
      by_cases matchCurrent : tag current = tag first <;> simp [matchCurrent]
    · simp [matchNext]

/-- The literal cyclic product equals the test at every consecutive
contact. Repeated vertices and a possible closing loop still read
their original Q entries. -/
theorem qRimEdges_product_eq_admits (tag : V → Q) (contacts : List V) :
    ((qRimEdges contacts).map (fun e => if tag e.1 = tag e.2 then (1 : K) else 0)).prod =
      if contacts.IsChain (fun x y => tag x = tag y) then 1 else 0 := by
  cases contacts with
  | nil => simp [qRimEdges]
  | cons first rest =>
    rw [qRimEdges,closeQrim_product]
    have exact : (tag first = tag first ∧ ∀ x ∈ rest, tag x = tag first) ↔
        (first::rest).IsChain (fun x y => tag x = tag y) := by
      constructor
      · rintro ⟨_,agree⟩
        have agreeAll (x : V) (mem : x ∈ first::rest) : tag x = tag first := by
          rcases List.mem_cons.mp mem with same | mem
          · rw [same]
          · exact agree x mem
        rw [List.isChain_iff_getElem]
        intro i step
        exact (agreeAll _ (List.getElem_mem (by omega))).trans (agreeAll _ (List.getElem_mem step)).symm
      · intro chain
        refine ⟨rfl,fun x mem => ?_⟩
        have aligned : ((first::rest).head?).map tag = some (tag x) :=
          QrimCoverage.headLabel_of_contact tag (first::rest) x (List.mem_cons_of_mem _ mem) chain
        exact Option.some.inj aligned.symm
    simp only [← exact,eq_self,true_and]

namespace QrimCoverage

variable {G : MultiGraph V E} {returns : Finset E} {column : V → Bool}

/-- All Q-rim entries of the original return-component list. -/
def value [Fintype V] (rim : QrimCoverage G returns column) (tag : V → Q) : K :=
  ∏ c : G.Components returns,
    ((qRimEdges (rim.contacts c)).map (fun e => if tag e.1.val = tag e.2.val then (1 : K) else 0)).prod

/-- The rim value is the indicator that the rim admits the tags. -/
theorem value_eq_indicator [Fintype V] (rim : QrimCoverage G returns column) (tag : V → Q) :
    rim.value (K := K) tag = if rim.Admits tag then 1 else 0 := by
  unfold QrimCoverage.value
  simp_rw [qRimEdges_product_eq_admits (fun x : {v : V // column v = true} => tag x.val)]
  by_cases full : rim.Admits tag
  · have each (c : G.Components returns) : (rim.contacts c).IsChain (fun x y => tag x.val = tag y.val) := full c
    simp [full,each]
  · have dead : ∃ c, ¬ (rim.contacts c).IsChain (fun x y => tag x.val = tag y.val) := by
      by_contra! stays
      exact full stays
    obtain ⟨c,dead⟩ := dead
    rw [ite_eq_right full]
    exact Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right dead)

/-- The first restriction at the literal cyclic Q entries, to one common tag on the column.
Its summands keep every input edge occurrence, vertex field and
row colour. Only the column domain varies with its fixed tag. -/
theorem sum_rim_eq_sum_restricted [Fintype V] [Fintype E] [Fintype C] [Fintype Q]
    (rim : QrimCoverage G returns column) (connected : ∀ i j, G.componentSetoid Finset.univ i j)
    (root : V) (rootColumn : column root = true)
    (tag : C → Q) (edges : E → C → C → K) (fields : V → C → K) :
    let old (σ : V → C) := (∏ e, edges e (σ (G.src e)) (σ (G.dst e))) * ∏ v, fields v (σ v)
    ∑ σ, old σ * rim.value (tag ∘ σ) =
      ∑ t : Q, ∑ σ, if ∀ v, column v = true → tag (σ v) = t then old σ else 0 := by
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let term := (∏ e, edges e (σ (G.src e)) (σ (G.dst e))) * ∏ v, fields v (σ v)
  change term * rim.value (tag ∘ σ) = ∑ t : Q, if ∀ v, column v = true → tag (σ v) = t then term else 0
  rw [value_eq_indicator,rim.admits_iff_constant_at_column connected root rootColumn (tag ∘ σ)]
  simp only [Function.comp_apply]
  rw [Finset.sum_eq_single (tag (σ root))]
  · split_ifs <;> simp
  · intro t _ different
    exact ite_eq_right (fun on => different (on root rootColumn).symm)
  · simp

end QrimCoverage

end SymPlGH.TwoSorted
