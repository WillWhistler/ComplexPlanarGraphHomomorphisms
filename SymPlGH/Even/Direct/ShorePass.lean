module

public import SymPlGH.Even.Direct.ShoreLaw
public import SymPlGH.Even.Direct.CornerPass

/-!
# A corner of either shore passes a host path of fringe leaves, on the drawing

See Section 14. The
drawing identity of `cornerPass_region` holds at the corners of both shores: the corner of the
shore `s` (`P` on the shore L, `Q` on the shore R) moved past the fringe leaves of a host path gets a
chain of strips of its own strand on its stem, one for each old ribbon of the leaves, with the
crossing block `shoreCross s` (`ReplayTable.shoreStem_region`, `ReplayTable.shorePass_region`).

* `ReplayTable.cornerNode_entry`: the corner coupon of a shore is its host matrix.
* `ReplayTable.shoreCornerPath_region`, `ReplayTable.shorePathCorner_region`: a corner before or
  after a host path is the product of its host matrix with those of the leaves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The chain of strips of a stem is the crossing block** (Theorem 14.1): the strips of the crossings
`ξ` from the leg ribbon `prev` at the colour `i` to the last leg ribbon at the colour `u`, summed over
the inner leg ribbons, are `shoreCross s ξ i u` at the outside parts `c e` and the leaf parts `c (σ e)`. -/
theorem shoreStem_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (σ : ℕ → ℕ) (u : ℕ) (hu : u < T.q) :
    ∀ (ξ : List (ℕ × Bool)) (gs : List ℕ) (prev i : ℕ) (c : ℕ → List ℕ), ξ ≠ [] → ξ.length = gs.length →
      (prev :: gs).Nodup → (∀ e ∈ ξ.map Prod.fst, e ∉ prev :: gs ∧ σ e ∉ prev :: gs) →
      (ξ.map Prod.fst).Nodup → (∀ e ∈ ξ.map Prod.fst, ∀ e' ∈ ξ.map Prod.fst, σ e = σ e' → e = e') →
      (∀ e ∈ ξ.map Prod.fst, ∀ e' ∈ ξ.map Prod.fst, σ e ≠ e') →
      word prev = [(T.L.strand s,false)] → (∀ g ∈ gs, word g = [(T.L.strand s,false)]) →
      (∀ e ∈ ξ.map Prod.fst, word (σ e) = word e) →
      (∀ e ∈ ξ.map Prod.fst, Valid T.alphabet.dim (word e) (c e) ∧ Valid T.alphabet.dim (word e) (c (σ e))) →
      c prev = [i] → c (gs.getLastD prev) = [u] →
      regionValue T.alphabet ws word gs.dropLast (linkNodes (T.strip s) prev (stemLinks σ ξ gs)) c =
        T.shoreCross s word (negCross ξ) i u c (relabel σ (ξ.map Prod.fst) c) := by
  intro ξ
  induction ξ with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons x ξ ih =>
      obtain ⟨e,b⟩ := x
      intro gs prev i c _ len ndg apart nd₁ σinj σapart wp wg wσ valid cp cu
      obtain ⟨g,gs',rfl⟩ : ∃ g gs', gs = g :: gs' := by
        cases gs with
        | nil => simp at len
        | cons g gs' => exact ⟨g,gs',rfl⟩
      simp only [List.length_cons,Nat.add_right_cancel_iff] at len
      have eMem : e ∈ ((e,b) :: ξ).map Prod.fst := List.mem_cons_self
      obtain ⟨ve,vσ⟩ := valid e eMem
      have wσe : word (σ e) = word e := wσ e eMem
      obtain ⟨eOut,σOut⟩ := apart e eMem
      have pg : prev ≠ g := fun h => (List.nodup_cons.mp ndg).1 (h ▸ List.mem_cons_self)
      have ep : e ≠ prev := fun h => eOut (h ▸ List.mem_cons_self)
      have eg : e ≠ g := fun h => eOut (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have σp : σ e ≠ prev := fun h => σOut (h ▸ List.mem_cons_self)
      have σg : σ e ≠ g := fun h => σOut (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have eσ : e ≠ σ e := fun h => σapart e eMem e eMem h.symm
      have wgg : word g = [(T.L.strand s,false)] := wg g List.mem_cons_self
      -- the value of the first strip at the colours `i` on `prev` and `x` on `g`
      have strip : ∀ (c' : ℕ → List ℕ) (x : ℕ), c' prev = [i] → c' g = [x] → c' e = c e → c' (σ e) = c (σ e) →
          vertexTensor T.alphabet ws word c'
            (if b then stripNode (T.strip s) g e (σ e) prev else stripNode (T.strip s) prev (σ e) e g) =
          (if b then wordBlock T.q (T.pass s) (word e) i x (c e) (c (σ e))
            else wordBlock T.q (T.pass s) (word e) x i (c (σ e)) (c e)) := by
        intro c' x hp hg he hσ
        cases b
        · simp only [Bool.false_eq_true,↓reduceIte]
          exact vertexTensor_strip T ws word c' s prev (σ e) e g (word e) i x (c (σ e)) (c e) wp wgg wσe rfl hp hg
            hσ he (valid_length vσ) (valid_length ve)
        · simp only [↓reduceIte]
          exact vertexTensor_strip T ws word c' s g e (σ e) prev (word e) x i (c e) (c (σ e)) wgg wp rfl wσe hg hp
            he hσ (valid_length ve) (valid_length vσ)
      have relE : relabel σ (((e,b) :: ξ).map Prod.fst) c e = c (σ e) := by simp [relabel]
      have shape : linkNodes (T.strip s) prev (stemLinks σ ((e,b) :: ξ) (g :: gs')) =
          (if b then stripNode (T.strip s) g e (σ e) prev else stripNode (T.strip s) prev (σ e) e g) ::
            linkNodes (T.strip s) g (stemLinks σ ξ gs') := by
        cases b <;> rfl
      rw [shape]
      set v := (if b then stripNode (T.strip s) g e (σ e) prev else stripNode (T.strip s) prev (σ e) e g) with hv
      set blk : ℕ → K := fun x => if b then wordBlock T.q (T.pass s) (word e) i x (c e) (c (σ e))
        else wordBlock T.q (T.pass s) (word e) x i (c (σ e)) (c e) with hblk
      have cross : ∀ (F : ℕ → K),
          (∀ x, x < T.q → F x = T.shoreCross s word (negCross ξ) x u c (relabel σ (((e,b) :: ξ).map Prod.fst) c)) →
          ∑ x : Fin (T.alphabet.dim (T.L.strand s)), blk x.val * F x.val =
            T.shoreCross s word (negCross ((e,b) :: ξ)) i u c (relabel σ (((e,b) :: ξ).map Prod.fst) c) := by
        intro F hF
        have dimEq := sum_dim_eq T (T.dim_strand s) (fun x => blk x * F x)
        beta_reduce at dimEq
        rw [dimEq]
        simp only [negCross,List.map_cons] at hF ⊢
        simp only [shoreCross,relE]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hF x.val x.isLt]
        cases b <;> simp [hblk,relabel]
      cases gs' with
      | nil =>
          have ξnil : ξ = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
          subst ξnil
          have cg : c g = [u] := cu
          rw [show ([g] : List ℕ).dropLast = [] from rfl]
          simp only [stemLinks,linkNodes,regionValue,sumCol,List.map_cons,List.map_nil,
            List.prod_cons,List.prod_nil,mul_one]
          rw [hv,strip c u cp cg rfl rfl]
          have relE' : relabel σ [e] c e = c (σ e) := by simp [relabel]
          simp only [negCross,shoreCross,List.map_cons,List.map_nil,relE',mul_ite,mul_one,mul_zero]
          rw [Finset.sum_eq_single ⟨u,hu⟩ (fun x _ hx => by
            have : x.val ≠ u := fun h => hx (Fin.ext h)
            simp [this]) (by simp)]
          cases b <;> simp
      | cons g' gs'' =>
          have ξne : ξ ≠ [] := by
            intro h; subst h; simp at len
          have ndRest : (g :: g' :: gs'').Nodup := (List.nodup_cons.mp ndg).2
          have stripAway : ∀ e' ∈ (g' :: gs'').dropLast, e' ∉ v.2.map Prod.fst := by
            intro e' he' hp
            have inRest : e' ∈ g' :: gs'' := List.dropLast_subset _ he'
            have pOut : e' ≠ prev := fun h => (List.nodup_cons.mp ndg).1 (h ▸ List.mem_cons_of_mem _ inRest)
            have gOut : e' ≠ g := fun h => (List.nodup_cons.mp ndRest).1 (h ▸ inRest)
            have eOut' : e' ≠ e := fun h => eOut (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))
            have σOut' : e' ≠ σ e := fun h => σOut (h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest))
            rw [hv] at hp
            cases b <;> simp [stripNode] at hp <;> tauto
          have dl : (g :: g' :: gs'').dropLast = g :: (g' :: gs'').dropLast := rfl
          rw [dl]
          unfold regionValue
          rw [sumCol_cons_single T.alphabet.dim word g (T.L.strand s) wgg]
          have ξsub : ∀ e' ∈ ξ.map Prod.fst, e' ∈ ((e,b) :: ξ).map Prod.fst := fun e' he' => List.mem_cons_of_mem _ he'
          have each : ∀ x : Fin (T.alphabet.dim (T.L.strand s)),
              sumCol T.alphabet.dim word (g' :: gs'').dropLast
                (fun c' => ((v :: linkNodes (T.strip s) g (stemLinks σ ξ (g' :: gs''))).map
                  (vertexTensor T.alphabet ws word c')).prod) (Function.update c g [x.val]) =
              blk x.val * T.shoreCross s word (negCross ξ) x.val u c (relabel σ (((e,b) :: ξ).map Prod.fst) c) := by
            intro x
            simp only [List.map_cons,List.prod_cons]
            rw [sumCol_mul_left T.alphabet.dim word _ _ _
              (fun c' e' l he' => vertexTensor_update T.alphabet ws word c' v e' l (stripAway e' he'))]
            rw [hv,strip (Function.update c g [x.val]) x.val (by rw [Function.update_of_ne pg]; exact cp)
              (Function.update_self ..) (Function.update_of_ne eg ..) (Function.update_of_ne σg ..)]
            simp only [hblk]
            congr 1
            have lastNe : (g' :: gs'').getLastD g ≠ g := fun h =>
              (List.nodup_cons.mp ndRest).1 (h ▸ getLastD_mem_cons g' gs'' g)
            have step := ih (g' :: gs'') g x.val (Function.update c g [x.val]) ξne len ndRest
              (fun e' he' => ⟨fun hm => (apart e' (ξsub e' he')).1 (List.mem_cons_of_mem _ hm),
                fun hm => (apart e' (ξsub e' he')).2 (List.mem_cons_of_mem _ hm)⟩)
              (List.nodup_cons.mp nd₁).2 (fun a ha a' ha' => σinj a (ξsub a ha) a' (ξsub a' ha'))
              (fun a ha a' ha' => σapart a (ξsub a ha) a' (ξsub a' ha')) wgg
              (fun g₀ hg₀ => wg g₀ (List.mem_cons_of_mem _ hg₀)) (fun a ha => wσ a (ξsub a ha))
              (fun a ha => by
                have ag : a ≠ g := fun h => (apart a (ξsub a ha)).1 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                have σag : σ a ≠ g := fun h => (apart a (ξsub a ha)).2 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                rw [Function.update_of_ne ag,Function.update_of_ne σag]
                exact valid a (ξsub a ha))
              (Function.update_self ..)
              (by rw [Function.update_of_ne lastNe]; exact cu)
            unfold regionValue at step
            rw [step]
            rw [T.shoreCross_congr_outer s word c (Function.update c g [x.val]) _ (negCross ξ) (fun a ha => by
              rw [negCross_fst] at ha
              exact Function.update_of_ne (fun h => (apart a (ξsub a ha)).1
                (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)) _ _)]
            refine T.shoreCross_congr s word c _ _ (negCross ξ) (fun a ha => ?_) _ _
            rw [negCross_fst] at ha
            have σag : σ a ≠ g := fun h => (apart a (ξsub a ha)).2 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            simp [relabel,ha,Function.update_of_ne σag]
          simp only [each]
          exact cross _ fun _ _ => rfl

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The corner coupon of the shore `s` at the colours `i` (leg), `a` (host in), `b` (host out) is the
entry `(a, b)` of its host matrix `C_i`. -/
theorem cornerNode_entry (s : Bool) (ws : WordProgram) (word : ℕ → Word) (c : ℕ → List ℕ) (leg hin hout i a b : ℕ)
    (ha : a < T.q) (hb : b < T.q) (cl : c leg = [i]) (ca : c hin = [a]) (cb : c hout = [b]) :
    vertexTensor T.alphabet ws word c (cornerNode (T.L.corner s) leg hin hout) = T.cornerMat s i ⟨a,ha⟩ ⟨b,hb⟩ := by
  cases s
  · rw [show T.L.corner false = T.L.cornerP from rfl,vertexTensor_P T ws word c leg hin hout,cl,ca,cb]
    rfl
  · rw [show T.L.corner true = T.L.cornerQ from rfl,vertexTensor_Q T ws word c leg hin hout,cl,ca,cb]
    rfl

/-- The corner `C (ℓ; a → h₀)` of the shore `s` followed by a host path from `h₀` to `b`, summed over `h₀` and the
internal ribbons of the path, is the entry `(a, b)` of `C_i` times the product of the host matrices. -/
theorem shoreCornerPath_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (fs : List FringeLeaf) (ℓ a b h₀ : ℕ)
    (c : ℕ → List ℕ) (i a₀ b₀ : ℕ) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cℓ : c ℓ = [i]) (ca : c a = [a₀]) (cb : c b = [b₀])
    (path : HostPath h₀ fs b) (nd : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (good : ∀ f ∈ fs, T.LeafGood word c f) (hosts : ∀ f ∈ fs, word f.hostOut = [(T.L.host,false)])
    (wh₀ : word h₀ = [(T.L.host,false)]) (ℓOut : ℓ ∉ h₀ :: fs.flatMap leafRibbons)
    (aOut : a ∉ h₀ :: fs.flatMap leafRibbons) (bOut : b ≠ h₀) :
    regionValue T.alphabet ws word (h₀ :: pathInternal fs) (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) c =
      (T.cornerMat s i * (fs.map (T.leafMat word c)).prod) ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ := by
  have h₀R : h₀ ∉ fs.flatMap leafRibbons := (List.nodup_cons.mp nd).1
  have internalR : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  have cornerAway : ∀ e ∈ pathInternal fs, e ∉ (cornerNode (T.L.corner s) ℓ a h₀).2.map Prod.fst := by
    intro e he hp
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ℓOut (List.mem_cons_of_mem _ (internalR _ he))
    · exact aOut (List.mem_cons_of_mem _ (internalR _ he))
    · exact h₀R (internalR _ he)
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word h₀ T.L.host wh₀]
  have each : ∀ m : Fin (T.alphabet.dim T.L.host),
      sumCol T.alphabet.dim word (pathInternal fs)
        (fun c' => ((cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)).map
          (vertexTensor T.alphabet ws word c')).prod) (Function.update c h₀ [m.val]) =
      T.cornerMat s i ⟨a₀,ha₀⟩ ⟨m.val,T.dim_host ▸ m.isLt⟩ *
        (fs.map (T.leafMat word c)).prod ⟨m.val,T.dim_host ▸ m.isLt⟩ ⟨b₀,hb₀⟩ := by
    intro m
    have hm : m.val < T.q := T.dim_host ▸ m.isLt
    simp only [List.map_cons,List.prod_cons]
    rw [sumCol_mul_left T.alphabet.dim word _ _ _
      (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (cornerAway e he))]
    have ℓh₀ : ℓ ≠ h₀ := fun h => ℓOut (h ▸ List.mem_cons_self)
    have ah₀ : a ≠ h₀ := fun h => aOut (h ▸ List.mem_cons_self)
    rw [T.cornerNode_entry s ws word _ ℓ a h₀ i a₀ m.val ha₀ hm (by rw [Function.update_of_ne ℓh₀]; exact cℓ)
      (by rw [Function.update_of_ne ah₀]; exact ca) (Function.update_self ..)]
    congr 1
    have reg := T.hostPath_region ws word b₀ hb₀ fs h₀ b m.val hm (Function.update c h₀ [m.val]) path nd
      (fun f hf => T.leafGood_update word c f h₀ _ (fun link hl =>
        ⟨fun e => h₀R (by rw [← e]; exact List.mem_flatMap.mpr ⟨f,hf,(link_mem_leafRibbons f link hl).1⟩),
          fun e => h₀R (by rw [← e]; exact List.mem_flatMap.mpr ⟨f,hf,(link_mem_leafRibbons f link hl).2⟩)⟩)
        (good f hf))
      hosts (Function.update_self ..) (by rw [Function.update_of_ne bOut]; exact cb)
    unfold regionValue at reg
    rw [reg,show fs.map (T.leafMat word (Function.update c h₀ [m.val])) = fs.map (T.leafMat word c) from
      List.map_congr_left fun f hf => T.leafMat_congr word c _ f fun e he => Function.update_of_ne (fun e' =>
        h₀R (by rw [← e']; exact List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩)) _ _]
  rw [Finset.sum_congr rfl fun m _ => each m]
  rw [Matrix.mul_apply]
  exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun m => rfl


/-- A host path from `a` to `h₀` followed by the corner `C (ℓ; h₀ → b)` of the shore `s`, summed over `h₀` and the
internal ribbons of the path, is the entry `(a, b)` of the product of the host matrices times `C_u`. -/
theorem shorePathCorner_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (fs : List FringeLeaf) (ℓ a b h₀ : ℕ)
    (c : ℕ → List ℕ) (u a₀ b₀ : ℕ) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cℓ : c ℓ = [u]) (ca : c a = [a₀]) (cb : c b = [b₀])
    (path : HostPath a fs h₀) (nd : (a :: fs.flatMap leafRibbons).Nodup) (ne : fs ≠ [])
    (good : ∀ f ∈ fs, T.LeafGood word c f) (hosts : ∀ f ∈ fs, word f.hostOut = [(T.L.host,false)])
    (wh₀ : word h₀ = [(T.L.host,false)]) (ℓOut : ℓ ∉ a :: fs.flatMap leafRibbons)
    (bOut : b ∉ a :: fs.flatMap leafRibbons) (h₀PI : h₀ ∉ pathInternal fs)
    (h₀Old : ∀ f ∈ fs, ∀ e ∈ leafOld f, e ≠ h₀) :
    regionValue T.alphabet ws word (h₀ :: pathInternal fs) (fs.flatMap (FringeLeaf.nodes T) ++
        [cornerNode (T.L.corner s) ℓ h₀ b]) c =
      ((fs.map (T.leafMat word c)).prod * T.cornerMat s u) ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ := by
  have h₀R : h₀ ∈ fs.flatMap leafRibbons := path_finish_mem fs a h₀ path ne
  have aR : a ∉ fs.flatMap leafRibbons := (List.nodup_cons.mp nd).1
  have h₀a : h₀ ≠ a := fun h => aR (h ▸ h₀R)
  have internalR : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  have cornerAway : ∀ e ∈ pathInternal fs, e ∉ (cornerNode (T.L.corner s) ℓ h₀ b).2.map Prod.fst := by
    intro e he hp
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ℓOut (List.mem_cons_of_mem _ (internalR _ he))
    · exact h₀PI he
    · exact bOut (List.mem_cons_of_mem _ (internalR _ he))
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word h₀ T.L.host wh₀]
  have each : ∀ m : Fin (T.alphabet.dim T.L.host),
      sumCol T.alphabet.dim word (pathInternal fs)
        (fun c' => ((fs.flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) ℓ h₀ b]).map
          (vertexTensor T.alphabet ws word c')).prod) (Function.update c h₀ [m.val]) =
      (fs.map (T.leafMat word c)).prod ⟨a₀,ha₀⟩ ⟨m.val,T.dim_host ▸ m.isLt⟩ *
        T.cornerMat s u ⟨m.val,T.dim_host ▸ m.isLt⟩ ⟨b₀,hb₀⟩ := by
    intro m
    have hm : m.val < T.q := T.dim_host ▸ m.isLt
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show (fun c' => ((fs.flatMap (FringeLeaf.nodes T)).map (vertexTensor T.alphabet ws word c')).prod *
        vertexTensor T.alphabet ws word c' (cornerNode (T.L.corner s) ℓ h₀ b)) =
        (fun c' => vertexTensor T.alphabet ws word c' (cornerNode (T.L.corner s) ℓ h₀ b) *
          ((fs.flatMap (FringeLeaf.nodes T)).map (vertexTensor T.alphabet ws word c')).prod) from
      funext fun _ => mul_comm _ _]
    rw [sumCol_mul_left T.alphabet.dim word _ _ _
      (fun c' e l he => vertexTensor_update T.alphabet ws word c' _ e l (cornerAway e he)),mul_comm]
    have ℓh₀ : ℓ ≠ h₀ := fun h => ℓOut (List.mem_cons_of_mem _ (h ▸ h₀R))
    have bh₀ : b ≠ h₀ := fun h => bOut (List.mem_cons_of_mem _ (h ▸ h₀R))
    rw [T.cornerNode_entry s ws word _ ℓ h₀ b u m.val b₀ hm hb₀ (by rw [Function.update_of_ne ℓh₀]; exact cℓ)
      (Function.update_self ..) (by rw [Function.update_of_ne bh₀]; exact cb)]
    congr 1
    have reg := T.hostPath_region ws word m.val hm fs a h₀ a₀ ha₀ (Function.update c h₀ [m.val]) path nd
      (fun f hf => T.leafGood_update word c f h₀ _ (fun link hl =>
        ⟨h₀Old f hf _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩)),
          h₀Old f hf _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨link,hl,by simp⟩))⟩) (good f hf))
      hosts (by rw [Function.update_of_ne (Ne.symm h₀a)]; exact ca) (Function.update_self ..)
    unfold regionValue at reg
    rw [reg,show fs.map (T.leafMat word (Function.update c h₀ [m.val])) = fs.map (T.leafMat word c) from
      List.map_congr_left fun f hf => T.leafMat_congr word c _ f fun e he =>
        Function.update_of_ne (h₀Old f hf e he) _ _]
  rw [Finset.sum_congr rfl fun m _ => each m]
  rw [Matrix.mul_apply]
  exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun m => rfl

end ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

end ReplayTable

end SymPlGH.Record.Direct
