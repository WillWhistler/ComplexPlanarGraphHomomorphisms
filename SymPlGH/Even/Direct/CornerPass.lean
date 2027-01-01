module

public import SymPlGH.Even.Direct.Leaf.LeafLaw
public import SymPlGH.Even.Direct.Seed.SeedSums

/-!
# The corner `P` passes a host path of fringe leaves, on the drawing

See Section 14. On the drawing, the
corner `P` of the shore L moved past the fringe leaves of a host path gets a chain of strips on its
stem, one for each old ribbon of the leaves (`stemLinks`): a ribbon `e` running into a leaf is cut,
the strip reads it on its outside part `e` and writes the leaf part `σ e`; a ribbon running out of
a leaf is cut the other way, the strip reading the leaf part `σ e` and writing `e`, its leg read
towards the root.

* `stemLinks`: the strips of the stem for a list of crossings.
* `relabel`: the assignment the leaves read after the cut.
* `ReplayTable.stemChain_region`: the chain of strips of the crossings, summed over its inner leg
  ribbons, is the crossing block `crossBlock`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

/-- The strips of a stem for the crossings `ξ`, with the leg ribbons `gs` after each strip (the last
one the new corner leg) and the leaf parts `σ e` of the cut ribbons. -/
def stemLinks (σ : ℕ → ℕ) : List (ℕ × Bool) → List ℕ → List StripLink
  | (e,b) :: ξ, g :: gs => (if b then (e,σ e,g,false) else (σ e,e,g,true)) :: stemLinks σ ξ gs
  | _, _ => []

/-- The assignment read by the leaves after the cut: the leaf part `σ e` on every cut ribbon `e`. -/
def relabel (σ : ℕ → ℕ) (es : List ℕ) (c : ℕ → List ℕ) : ℕ → List ℕ :=
  fun e => if e ∈ es then c (σ e) else c e

/-- The last entry of a nonempty list is a member. -/
theorem getLastD_mem_cons (a : ℕ) (l : List ℕ) (d : ℕ) : (a :: l).getLastD d ∈ a :: l := by
  induction l generalizing a with
  | nil => exact List.mem_cons_self
  | cons b l ih => exact List.mem_cons_of_mem _ (ih b)

/-- A nonempty list is its prefix without the last entry followed by the last entry. -/
theorem cons_eq_dropLast_getLastD (a : ℕ) (l : List ℕ) (d : ℕ) : a :: l = (a :: l).dropLast ++ [(a :: l).getLastD d] := by
  induction l generalizing a d with
  | nil => rfl
  | cons b l ih =>
      have := ih b a
      change a :: b :: l = a :: ((b :: l).dropLast ++ [(b :: l).getLastD a])
      rw [← this]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

/-! ## Two regions on disjoint ribbons; relabelling the summed ribbons -/

section Split

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- **Two regions on disjoint internal ribbons multiply** (Section 14). -/
theorem regionValue_append (ws : WordProgram) (word : ℕ → Word) (I₁ I₂ : List ℕ) (R₁ R₂ : List MacroVertex)
    (nd₁ : I₁.Nodup) (away₁ : ∀ v ∈ R₁, ∀ e ∈ I₂, e ∉ v.2.map Prod.fst)
    (away₂ : ∀ v ∈ R₂, ∀ e ∈ I₁, e ∉ v.2.map Prod.fst) (c : ℕ → List ℕ) :
    regionValue A ws word (I₁ ++ I₂) (R₁ ++ R₂) c = regionValue A ws word I₁ R₁ c * regionValue A ws word I₂ R₂ c := by
  unfold regionValue
  rw [sumCol_append]
  simp only [List.map_append,List.prod_append]
  have inner : ∀ c₁ : ℕ → List ℕ, sumCol A.dim word I₂
      (fun c' => (R₁.map (vertexTensor A ws word c')).prod * (R₂.map (vertexTensor A ws word c')).prod) c₁ =
      (R₁.map (vertexTensor A ws word c₁)).prod * regionValue A ws word I₂ R₂ c₁ := fun c₁ =>
    sumCol_mul_left A.dim word I₂ _ _ (fun c' e l he => prod_update A ws word R₁ c' e l fun v hv => away₁ v hv e he) c₁
  simp only [inner]
  rw [sumCol_congr A.dim word I₁ nd₁ _ (fun c₁ => regionValue A ws word I₂ R₂ c *
      (R₁.map (vertexTensor A ws word c₁)).prod) c fun c₁ _ out => by
    rw [mul_comm]
    congr 1
    refine regionValue_eq_of_agree A ws word R₂ I₂ c c₁ fun e _ hp => out e fun he => ?_
    obtain ⟨v,hv,hp'⟩ := List.mem_flatMap.mp hp
    exact away₂ v hv e he hp']
  rw [sumCol_mul_left A.dim word I₁ _ _ (fun _ _ _ _ => rfl),mul_comm]
  rfl

end Split

/-- An entry of the matrix column sum is the column sum of the entries. -/
theorem sumColM_apply {K : Type} [CommRing K] {n : ℕ} (dim : ℕ → ℕ) (word : ℕ → Word) (a b : Fin n) :
    ∀ (es : List ℕ) (F : (ℕ → List ℕ) → Matrix (Fin n) (Fin n) K) (c : ℕ → List ℕ),
      sumColM dim word es F c a b = sumCol dim word es (fun c' => F c' a b) c
  | [], _, _ => rfl
  | e :: es, F, c => by
      simp only [sumColM,sumCol]
      rw [sumOver_matrix_apply]
      congr 1
      funext l
      exact sumColM_apply dim word a b es F _

/-- Updating the colouring of a name outside the summed ribbons commutes with the column sum. -/
theorem sumCol_update_out {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word) (x : ℕ) (l : List ℕ) :
    ∀ (es : List ℕ), x ∉ es → ∀ (F : (ℕ → List ℕ) → K) (c : ℕ → List ℕ),
      sumCol dim word es F (Function.update c x l) = sumCol dim word es (fun c' => F (Function.update c' x l)) c
  | [], _, _, _ => rfl
  | e' :: es, notIn, F, c => by
      have differ : x ≠ e' := fun h => notIn (h ▸ List.mem_cons_self)
      simp only [sumCol]
      congr 1
      funext l'
      rw [Function.update_comm differ]
      exact sumCol_update_out dim word x l es (fun h => notIn (List.mem_cons_of_mem _ h)) F _

/-- **Relabelling the summed ribbons**: summing the new ribbons `σ e` and reading them through
`relabel σ es` is summing the ribbons `es`, when the `σ e` carry the words of the `e`, are distinct
from each other and from the `e`, and are not read by the summand. -/
theorem sumCol_relabel {K : Type} [CommRing K] (dim : ℕ → ℕ) (word : ℕ → Word) (σ : ℕ → ℕ) :
    ∀ (es : List ℕ) (F : (ℕ → List ℕ) → K) (c : ℕ → List ℕ), es.Nodup → (es.map σ).Nodup →
      (∀ e ∈ es, word (σ e) = word e) → (∀ e ∈ es, ∀ e' ∈ es, σ e ≠ e') →
      (∀ c₁ c₂ : ℕ → List ℕ, (∀ x ∉ es.map σ, c₂ x = c₁ x) → F c₂ = F c₁) →
      sumCol dim word (es.map σ) (fun c' => F (relabel σ es c')) c = sumCol dim word es F c
  | [], F, c, _, _, _, _, _ => by
      simp only [List.map_nil,sumCol]
      congr 1
  | e :: rest, F, c, nd, ndσ, wσ, apart, indep => by
      have eRest : e ∉ rest := (List.nodup_cons.mp nd).1
      have σeRest : σ e ∉ rest.map σ := (List.nodup_cons.mp (by simpa using ndσ)).1
      have σeNot : ∀ e' ∈ rest, σ e' ≠ e := fun e' he' => apart e' (List.mem_cons_of_mem _ he') e List.mem_cons_self
      have eNotσ : e ∉ rest.map σ := fun h => by
        obtain ⟨e',he',hσ⟩ := List.mem_map.mp h
        exact σeNot e' he' hσ
      simp only [List.map_cons,sumCol]
      rw [wσ e List.mem_cons_self]
      congr 1
      funext l
      rw [sumCol_update_out dim word (σ e) l _ σeRest,sumCol_update_out dim word e l rest eRest]
      have σinj : ∀ e' ∈ rest, σ e' ≠ σ e := fun e' he' h => σeRest (h ▸ List.mem_map_of_mem he')
      have ih := sumCol_relabel dim word σ rest (fun c'' => F (Function.update c'' e l)) c (List.nodup_cons.mp nd).2
        (List.nodup_cons.mp (by simpa using ndσ)).2
        (fun e' he' => wσ e' (List.mem_cons_of_mem _ he'))
        (fun a ha a' ha' => apart a (List.mem_cons_of_mem _ ha) a' (List.mem_cons_of_mem _ ha'))
        (fun c₁ c₂ out => indep _ _ fun x hx => by
          by_cases hxe : x = e
          · subst hxe; simp
          · rw [Function.update_of_ne hxe,Function.update_of_ne hxe]
            exact out x fun h => hx (by simp only [List.map_cons,List.mem_cons]; exact Or.inr h))
      rw [← ih]
      congr 1
      funext c'
      apply indep
      intro x hx
      have xσe : x ≠ σ e := fun h => hx (by simp [h])
      by_cases hxe : x = e
      · subst hxe
        simp [relabel,Function.update_self]
      · rw [Function.update_of_ne hxe]
        by_cases hxr : x ∈ rest
        · have : σ x ≠ σ e := σinj x hxr
          simp [relabel,hxr,this]
        · simp [relabel,hxr,hxe,xσe]

/-- A fringe leaf with its old ribbons renamed by `σ` (its decoder input and the `Y` ribbons of its
leg chain); its leg and host ribbons are kept. -/
def renameLeaf (σ : ℕ → ℕ) (f : FringeLeaf) : FringeLeaf :=
  { f with input := σ f.input, links := f.links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2) }

/-- A host path moved to start at `a` and end at `h`, its inner host ribbons kept. -/
def shiftPath (a h : ℕ) : List FringeLeaf → List FringeLeaf
  | [] => []
  | [f] => [{ f with hostIn := a, hostOut := h }]
  | f :: g :: rest => { f with hostIn := a } :: shiftPath g.hostIn h (g :: rest)

/-- Shifting a nonempty host path gives a host path from the new start to the new end. -/
theorem hostPath_shift (h : ℕ) : ∀ (fs : List FringeLeaf) (start finish a : ℕ), fs ≠ [] → HostPath start fs finish →
    HostPath a (shiftPath a h fs) h
  | [], _, _, _, ne, _ => absurd rfl ne
  | [f], _, _, a, _, _ => ⟨rfl,rfl⟩
  | f :: g :: rest, _, finish, a, _, path => by
      obtain ⟨_,path'⟩ := path
      refine ⟨rfl,?_⟩
      have gIn : g.hostIn = f.hostOut := path'.1
      have := hostPath_shift h (g :: rest) f.hostOut finish g.hostIn (List.cons_ne_nil _ _) path'
      show HostPath f.hostOut (shiftPath g.hostIn h (g :: rest)) h
      rw [← gIn]
      exact this

/-- The chain operator of renamed links agrees with the original chain operator when words and
colours agree. -/
theorem chainOp_rename {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (word : ℕ → Word) (σ : ℕ → ℕ)
    (c c' : ℕ → List ℕ) :
    ∀ links : List StripLink, (∀ l ∈ links, word (σ l.1) = word l.1 ∧ c (σ l.1) = c' l.1 ∧ c (σ l.2.1) = c' l.2.1) →
      T.chainOp word c (links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2)) = T.chainOp word c' links
  | [], _ => rfl
  | l :: rest, same => by
      simp only [List.map_cons,ReplayTable.chainOp]
      obtain ⟨w,h₁,h₂⟩ := same l List.mem_cons_self
      rw [chainOp_rename T word σ c c' rest fun l' hl' => same l' (List.mem_cons_of_mem _ hl')]
      simp only [w,h₁,h₂]

/-- The leaf matrix of a renamed leaf agrees with the original leaf matrix under the matching
colouring. -/
theorem leafMat_rename {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (word : ℕ → Word) (σ : ℕ → ℕ)
    (c c' : ℕ → List ℕ) (f : FringeLeaf)
    (same : ∀ e ∈ ReplayTable.leafOld f, word (σ e) = word e ∧ c (σ e) = c' e) :
    T.leafMat word c (renameLeaf σ f) = T.leafMat word c' f := by
  unfold ReplayTable.leafMat
  simp only [renameLeaf]
  rw [chainOp_rename T word σ c c' f.links fun l hl => by
    have m₁ : l.1 ∈ ReplayTable.leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have m₂ : l.2.1 ∈ ReplayTable.leafOld f := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    exact ⟨(same _ m₁).1,(same _ m₁).2,(same _ m₂).2⟩]
  obtain ⟨w,hc⟩ := same f.input List.mem_cons_self
  simp only [ReplayTable.decoderMat,w,hc]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Shifting a path does not change the leaf matrices. -/
theorem shiftPath_leafMat (word : ℕ → Word) (c : ℕ → List ℕ) (h : ℕ) :
    ∀ (fs : List FringeLeaf) (a : ℕ), (shiftPath a h fs).map (T.leafMat word c) = fs.map (T.leafMat word c)
  | [], _ => rfl
  | [f], _ => rfl
  | f :: g :: rest, a => by
      simp only [shiftPath,List.map_cons]
      rw [shiftPath_leafMat word c h (g :: rest) g.hostIn]
      rfl

/-- The renamed and shifted path of `cornerPass_region` has the host matrices of the old path read
through `relabel`. -/
theorem renamedPath_mats (word : ℕ → Word) (σ : ℕ → ℕ) (fs : List FringeLeaf) (a h₀ : ℕ)
    (wσ : ∀ e ∈ fs.flatMap leafOld, word (σ e) = word e) (c₁ : ℕ → List ℕ) :
    (shiftPath a h₀ (fs.map (renameLeaf σ))).map (T.leafMat word c₁) =
      fs.map (T.leafMat word (relabel σ (fs.flatMap leafOld) c₁)) := by
  rw [T.shiftPath_leafMat word c₁ h₀,List.map_map]
  refine List.map_congr_left fun f hf => ?_
  simp only [Function.comp]
  refine leafMat_rename T word σ c₁ _ f fun e he => ⟨wσ e (List.mem_flatMap.mpr ⟨f,hf,he⟩),?_⟩
  simp [relabel,List.mem_flatMap.mpr ⟨f,hf,he⟩]

end ReplayTable

/-- Renaming the `y`-names of the links does not change the legs. -/
theorem linkLegs_rename (σ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    linkLegs prev (links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2)) = linkLegs prev links
  | _, [] => rfl
  | prev, (_,_,next,_) :: rest => by
      simp only [List.map_cons,linkLegs]
      rw [linkLegs_rename σ next rest]

end SymPlGH.Record.Direct
