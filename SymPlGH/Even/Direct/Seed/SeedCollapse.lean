module

public import SymPlGH.Even.Direct.Seed.SeedAssembly

/-!
# The seed drawing at one colour per vertex: legs, host cycles and edges

Lemma 14.3: at a fixed colour of
every vertex the contraction over the shared ribbons factors through the black darts. Each vertex
term splits into a factor per black dart (`SeedPlan.dartFactor`): the corner of the first dart with
the fringe leaf, the leg of every other corner, and the dropped letter at the white angle after the
dart (`SeedPlan.gadgetTerm_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ) (S : SeedPlan) (ws : WordProgram) (word : ℕ → Word)

namespace SeedPlan

/-- The black darts of the seed. -/
def allDarts : List ℕ := S.verts.flatMap SeedVertex.darts

/-- The dart is the first black dart of its vertex. -/
def isFirst (d : ℕ) : Bool := S.verts.any fun v => v.first == d

/-- The host ribbon written after the corner of a black dart (after the fringe leaf at the first
dart of a vertex). -/
def hout (d : ℕ) : ℕ := if S.isFirst d then nm 7 d else nm 8 d

/-- The factor of a black dart of a vertex of the shore `s` at the colour `x`: the corner with the
fringe leaf at the first dart, the leg of the corner at every other dart, and the dropped letter at
the white angle after the dart. -/
def dartFactor (s : Bool) (x d : ℕ) (c : ℕ → List ℕ) : K' :=
  (if S.isFirst d then cornerIn T s x ((c (S.hin d)).headD 0) * cornerOut T s x ((c (nm 7 d)).headD 0)
    else if c (nm 4 d) = [x] then 1 else 0) * E.vec s 1 x (c (S.dropOf nm d))

/-- The constant of a vertex at the colour `x`. -/
def vertexConst (v : SeedVertex) (x : ℕ) : K' :=
  ι (E.vconst v.shore v.state) * ι (field v.shore v.state x) *
    E.gauge v.shore x ^ (gradeOf E.N (v.rest.length + 1))

end SeedPlan

/-- The drops of a tail, read dart by dart: the last dart drops its piece, every other dart the
letter of its junction. -/
theorem tailDrops_eq_map : ∀ (d : ℕ) (ds : List ℕ), (d :: ds).Nodup →
    tailDrops nm d ds = (d :: ds).map fun e => if e = (ds.getLast?).getD d then nm 0 e else nm 1 e
  | d, [], _ => by simp [tailDrops]
  | d, e :: rest, nd => by
      have dOut : d ∉ e :: rest := (List.nodup_cons.mp nd).1
      have lastMem : ((e :: rest).getLast?).getD d ∈ e :: rest := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e rest),Option.getD_some]
        exact List.getLast_mem _
      have dNe : d ≠ ((e :: rest).getLast?).getD d := fun h => dOut (h ▸ lastMem)
      have same : ((e :: rest).getLast?).getD d = (rest.getLast?).getD e := by
        cases rest with
        | nil => simp
        | cons a as =>
            rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]
            rfl
      rw [tailDrops,tailDrops_eq_map e rest (List.nodup_cons.mp nd).2,List.map_cons,List.map_cons,same]
      simp only [same ▸ dNe,↓reduceIte]
      rfl

namespace SeedPlan

variable {T E nm S word}

/-- The first dart of a vertex is first. -/
theorem isFirst_first (v : SeedVertex) (hv : v ∈ S.verts) : S.isFirst v.first = true := by
  simp only [isFirst,List.any_eq_true,beq_iff_eq]
  exact ⟨v,hv,rfl⟩

/-- The other darts of a vertex are not first. -/
theorem isFirst_rest (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (v : SeedVertex) (hv : v ∈ S.verts) (e : ℕ)
    (he : e ∈ v.rest) : S.isFirst e = false := by
  simp only [isFirst,List.any_eq_false,beq_iff_eq]
  intro w hw h
  have := S.owner_unique nd hv hw (List.mem_cons_of_mem _ he) (h ▸ List.mem_cons_self)
  subst this
  exact (List.nodup_cons.mp ((List.nodup_flatMap.mp nd).1 v hv)).1 (h ▸ he)

/-- The drop of a dart of a vertex is named by whether it is the last dart. -/
theorem dropOf_dart (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (v : SeedVertex) (hv : v ∈ S.verts) (d : ℕ)
    (hd : d ∈ v.darts) : S.dropOf nm d = if d = (v.rest.getLast?).getD v.first then nm 0 d else nm 1 d := by
  unfold dropOf
  congr 1
  apply propext
  simp only [List.any_eq_true,beq_iff_eq,lastDart]
  constructor
  · rintro ⟨w,hw,h⟩
    have lastMem : (w.rest.getLast?).getD w.first ∈ w.darts := by
      cases hr : w.rest.getLast? with
      | none => exact List.mem_cons_self
      | some a => exact List.mem_cons_of_mem _ (List.mem_of_getLast? hr)
    have := S.owner_unique nd hv hw hd (h ▸ lastMem)
    subst this
    exact h.symm
  · intro h
    exact ⟨v,hv,h.symm⟩

/-- **A vertex term is a product over its black darts** (Lemma 14.13): the constant of the vertex
times the factor of each black dart. -/
theorem gadgetTerm_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (v : SeedVertex) (hv : v ∈ S.verts)
    (x : ℕ) (c : ℕ → List ℕ) :
    S.gadgetTerm T E nm v x c = vertexConst T E v x * (v.darts.map fun d => S.dartFactor T E nm v.shore x d c).prod := by
  have vnd : v.darts.Nodup := (List.nodup_flatMap.mp nd).1 v hv
  have drops : tailDrops nm v.first v.rest = v.darts.map (S.dropOf nm) := by
    rw [tailDrops_eq_map nm v.first v.rest vnd]
    exact List.map_congr_left fun d hd => (S.dropOf_dart nd v hv d hd).symm
  have restFactors : (v.rest.map fun d => S.dartFactor T E nm v.shore x d c) =
      v.rest.map fun d => (if c (nm 4 d) = [x] then (1 : K') else 0) * E.vec v.shore 1 x (c (S.dropOf nm d)) :=
    List.map_congr_left fun d hd => by simp [dartFactor,S.isFirst_rest nd v hv d hd]
  unfold gadgetTerm vertexConst
  rw [drops]
  simp only [SeedVertex.darts,List.map_cons,List.prod_cons]
  rw [restFactors]
  simp only [List.prod_map_mul,dartFactor,S.isFirst_first v hv,↓reduceIte,List.map_map,Function.comp_def]
  ring

/-- The vertices of a plan with distinct darts are distinct. -/
theorem verts_nodup (nd : (S.verts.flatMap SeedVertex.darts).Nodup) : S.verts.Nodup := by
  have aux : ∀ l : List SeedVertex, (l.flatMap SeedVertex.darts).Nodup → l.Nodup := by
    intro l
    induction l with
    | nil => intro _; exact List.nodup_nil
    | cons v l ih =>
        intro h
        rw [List.flatMap_cons] at h
        refine List.nodup_cons.mpr ⟨fun hv => ?_,ih (List.nodup_append.mp h).2.1⟩
        exact (List.nodup_append.mp h).2.2 v.first List.mem_cons_self v.first
          (List.mem_flatMap.mpr ⟨v,hv,List.mem_cons_self⟩) rfl
  exact aux S.verts nd

/-- The colour of a black dart at a colouring `σ` of the vertices: the colour of its vertex. -/
def colOf (σ : Fin S.verts.length → Fin T.q) (d : ℕ) : ℕ :=
  match (List.finRange S.verts.length).find? (fun i => decide (d ∈ S.verts[i].darts)) with
  | some i => (σ i).val
  | none => 0

/-- The shore of a black dart: the shore of its vertex. -/
def shOf (d : ℕ) : Bool :=
  match (List.finRange S.verts.length).find? (fun i => decide (d ∈ S.verts[i].darts)) with
  | some i => S.verts[i].shore
  | none => false

/-- Finding the owner of a dart of the `i`-th vertex gives `i`. -/
theorem find_owner (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (i : Fin S.verts.length) (d : ℕ)
    (hd : d ∈ S.verts[i].darts) :
    (List.finRange S.verts.length).find? (fun j : Fin S.verts.length => decide (d ∈ S.verts[j].darts)) = some i := by
  cases hj : (List.finRange S.verts.length).find? (fun j : Fin S.verts.length => decide (d ∈ S.verts[j].darts)) with
  | none =>
      have := List.find?_eq_none.mp hj i (List.mem_finRange i)
      simp at this
      exact absurd hd this
  | some j =>
      have hdj : d ∈ S.verts[j].darts := by simpa using List.find?_some hj
      have same := S.owner_unique nd (List.getElem_mem _) (List.getElem_mem _) hd hdj
      have := (List.Nodup.getElem_inj_iff (S.verts_nodup nd)).mp same
      exact congrArg some (Fin.ext this).symm

/-- The colour of a dart of the `i`-th vertex is the colour of the vertex. -/
theorem colOf_dart (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (σ : Fin S.verts.length → Fin T.q)
    (i : Fin S.verts.length) (d : ℕ) (hd : d ∈ S.verts[i].darts) : S.colOf σ d = (σ i).val := by
  unfold colOf
  rw [S.find_owner nd i d hd]

/-- The shore of a dart of the `i`-th vertex is the shore of the vertex. -/
theorem shOf_dart (nd : (S.verts.flatMap SeedVertex.darts).Nodup)
    (i : Fin S.verts.length) (d : ℕ) (hd : d ∈ S.verts[i].darts) : S.shOf d = S.verts[i].shore := by
  unfold shOf
  rw [S.find_owner nd i d hd]

/-- **The vertex terms, dart by dart** (Lemma 14.13). -/
theorem prod_gadgetTerm (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (σ : Fin S.verts.length → Fin T.q)
    (c : ℕ → List ℕ) :
    ∏ i, S.gadgetTerm T E nm S.verts[i] (σ i).val c =
      (∏ i, vertexConst T E S.verts[i] (σ i).val) *
        (S.allDarts.map fun d => S.dartFactor T E nm (S.shOf d) (S.colOf σ d) d c).prod := by
  rw [Finset.prod_congr rfl fun (i : Fin S.verts.length) _ => S.gadgetTerm_eq nd S.verts[i] (List.getElem_mem _) (σ i).val c,
    Finset.prod_mul_distrib]
  congr 1
  rw [allDarts,prod_map_flatMap,← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun i _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine List.map_congr_left fun d hd => ?_
  rw [S.colOf_dart nd σ i d hd,S.shOf_dart nd i d hd]

/-- **The leg of a corner** (Section 14): summing the leg of the corner of a black dart that is not the
first of its vertex against the leg factor `[leg = x]` of its vertex sets the corner to `x`. -/
theorem leg_block (good : S.Good T E nm word) (v : SeedVertex) (hv : v ∈ S.verts) (d : ℕ) (hd : d ∈ v.rest)
    (x : ℕ) (hx : x < T.q) (c : ℕ → List ℕ) (a b : ℕ) (ha : c (S.hin d) = [a]) (hb : c (nm 8 d) = [b]) :
    sumCol T.alphabet.dim word [nm 4 d] (fun c' => (if c' (nm 4 d) = [x] then (1 : K') else 0) *
      vertexTensor T.alphabet ws word c' (S.otherCorner T nm v.shore d)) c = cornerIn T v.shore x a * cornerOut T v.shore x b := by
  have hinNe : S.hin d ≠ nm 4 d := by
    intro h
    obtain ⟨w,_,h' | ⟨d',_,h'⟩⟩ := S.mem_hostsOut nm ((good.hinShared v hv).2 d hd) <;> rw [h] at h' <;>
      exact absurd (good.inj _ _ _ _ (by omega) (by omega) h').1 (by omega)
  have n84 : nm 8 d ≠ nm 4 d := fun h => absurd (good.inj 8 d 4 d (by omega) (by omega) h).1 (by omega)
  rw [sumCol_strand T word v.shore (nm 4 d) (good.wLeg v hv d (List.mem_cons_of_mem _ hd))]
  rw [Finset.sum_eq_single ⟨x,hx⟩]
  · simp only [Function.update_self,↓reduceIte,one_mul,otherCorner]
    exact vertexTensor_corner T ws word v.shore _ _ _ _ x a b (Function.update_self _ _ _)
      (by rw [Function.update_of_ne hinNe,ha]) (by rw [Function.update_of_ne n84,hb])
  · intro i _ hi
    have : ([i.val] : List ℕ) ≠ [x] := fun e => hi (Fin.ext (List.singleton_inj.mp e))
    simp [this]
  · simp

end SeedPlan

end SymPlGH.Record.Direct
