module

public import SymPlGH.Even.Direct.Seed.SeedCollapse
public import SymPlGH.Even.Direct.Seed.SeedCycles

/-!
# The seed drawing at one colour per vertex: the legs of the corners

Lemma 14.3 (the copies of the strand at a vertex are joined to the
host inclusions of its black angles). At a fixed colour of every vertex the corners of the black
darts, the vertex terms and the edge coupons are read dart by dart (`SeedPlan.integrand_eq`), and the
sum over the legs of the corners sets every corner to the colour of its vertex
(`SeedPlan.sum_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {K' : Type} [Field K'] [StarRing K'] {T : ReplayTable K'}
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  {E : EntranceCoupons T ι block field} {nm : ℕ → ℕ → ℕ} {S : SeedPlan} {ws : WordProgram} {word : ℕ → Word}

namespace SeedPlan

omit [StarRing K'] in
/-- A product over the vertices of products over their darts is a product over all darts. -/
theorem prod_allDarts (g : ℕ → K') :
    (S.allDarts.map g).prod = (S.verts.map fun v => (v.darts.map g).prod).prod := by
  rw [allDarts,prod_map_flatMap]

/-- **The corners of the other darts, dart by dart**: the first dart of a vertex contributes `1`. -/
theorem others_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (c : ℕ → List ℕ) :
    ((S.others T nm).map (vertexTensor T.alphabet ws word c)).prod =
      (S.allDarts.map fun d => if S.isFirst d then (1 : K')
        else vertexTensor T.alphabet ws word c (S.otherCorner T nm (S.shOf d) d)).prod := by
  rw [prod_allDarts,others,prod_map_flatMap]
  refine congrArg List.prod (List.map_congr_left fun v hv => ?_)
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  simp only [SeedVertex.darts,List.map_cons,List.prod_cons,S.isFirst_first _ hv,↓reduceIte,one_mul,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun d hd => ?_)
  simp only [Function.comp_def,S.isFirst_rest nd _ hv d hd,Bool.false_eq_true,↓reduceIte]
  rw [S.shOf_dart nd ⟨i,hi⟩ d (List.mem_cons_of_mem _ hd)]
  rfl

variable (T E nm S ws word) in
/-- The factor of a black dart before the legs are summed: the corner of the first dart with the
fringe leaf, or the leg factor of the vertex with the corner of another dart. -/
def legFactor (σ : Fin S.verts.length → Fin T.q) (d : ℕ) (c : ℕ → List ℕ) : K' :=
  if S.isFirst d then cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
      cornerOut T (S.shOf d) (S.colOf σ d) ((c (nm 7 d)).headD 0)
  else (if c (nm 4 d) = [S.colOf σ d] then (1 : K') else 0) *
      vertexTensor T.alphabet ws word c (S.otherCorner T nm (S.shOf d) d)

/-- The product of the tensors of the edge nodes is the product of the edge values. -/
theorem edgeNodes_eq (more : WordProgram) (hws : ws = E.fixedWords ++ more) (c : ℕ → List ℕ) :
    ((S.edgeNodes T E nm).map (vertexTensor T.alphabet ws word c)).prod =
      (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c (S.dropOf nm e.1) ++ c (S.dropOf nm e.2)) []).prod := by
  simp only [edgeNodes,List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  simp [vertexTensor,edgeNode,portColour,hws,Expr.eval_append T.alphabet E.fixedWords more _ E.edgeWithin]

/-- **The integrand dart by dart** (Lemma 14.13). -/
theorem integrand_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (more : WordProgram)
    (hws : ws = E.fixedWords ++ more) (σ : Fin S.verts.length → Fin T.q) (c : ℕ → List ℕ) :
    nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm) c * ∏ i, S.gadgetTerm T E nm S.verts[i] (σ i).val c =
      (∏ i, vertexConst T E S.verts[i] (σ i).val) *
        ((S.allDarts.map fun d => legFactor T nm S ws word σ d c).prod *
          ((S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod *
            (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c (S.dropOf nm e.1) ++ c (S.dropOf nm e.2)) []).prod)) := by
  rw [S.prod_gadgetTerm nd σ c]
  simp only [nodeProd,List.map_append,List.prod_append]
  rw [S.others_eq nd c,edgeNodes_eq more hws c]
  have split : (S.allDarts.map fun d => S.dartFactor T E nm (S.shOf d) (S.colOf σ d) d c).prod =
      (S.allDarts.map fun d => if S.isFirst d then cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
          cornerOut T (S.shOf d) (S.colOf σ d) ((c (nm 7 d)).headD 0)
        else if c (nm 4 d) = [S.colOf σ d] then (1 : K') else 0).prod *
        (S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod := by
    rw [← List.prod_map_mul]
    rfl
  have legs : (S.allDarts.map fun d => if S.isFirst d then (1 : K')
        else vertexTensor T.alphabet ws word c (S.otherCorner T nm (S.shOf d) d)).prod *
      (S.allDarts.map fun d => if S.isFirst d then cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
          cornerOut T (S.shOf d) (S.colOf σ d) ((c (nm 7 d)).headD 0)
        else if c (nm 4 d) = [S.colOf σ d] then (1 : K') else 0).prod =
      (S.allDarts.map fun d => legFactor T nm S ws word σ d c).prod := by
    rw [← List.prod_map_mul]
    refine congrArg List.prod (List.map_congr_left fun d _ => ?_)
    unfold legFactor
    split_ifs <;> ring
  rw [split,← legs]
  ring

/-- Every dart of the seed plan is a dart of some vertex. -/
theorem mem_allDarts {d : ℕ} (h : d ∈ S.allDarts) : ∃ i : Fin S.verts.length, d ∈ S.verts[i].darts := by
  obtain ⟨v,hv,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
  exact ⟨⟨i,hi⟩,hd⟩

/-- The colour of a dart of the seed plan is below `q`. -/
theorem colOf_lt (nd : (S.verts.flatMap SeedVertex.darts).Nodup) (σ : Fin S.verts.length → Fin T.q) {d : ℕ}
    (h : d ∈ S.allDarts) : S.colOf σ d < T.q := by
  obtain ⟨i,hi⟩ := S.mem_allDarts h
  rw [S.colOf_dart nd σ i d hi]
  exact (σ i).isLt

/-- The legs of the other corners are the leg ribbons of the darts that are not first. -/
theorem legs_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) :
    S.allDarts.flatMap (fun d => if S.isFirst d then [] else [nm 4 d]) = S.legs nm := by
  rw [allDarts,List.flatMap_assoc,legs]
  refine List.flatMap_congr fun v hv => ?_
  simp only [SeedVertex.darts,List.flatMap_cons,S.isFirst_first v hv,↓reduceIte,List.nil_append]
  rw [List.map_eq_flatMap]
  exact List.flatMap_congr fun d hd => by simp [S.isFirst_rest nd v hv d hd]

/-- **The sum over the legs** (Section 14): every corner takes the colour of its vertex. -/
theorem sum_legs (good : S.Good T E nm word) (σ : Fin S.verts.length → Fin T.q) (c : ℕ → List ℕ)
    (hosts : ∀ d ∈ S.allDarts, (∃ a, c (S.hin d) = [a]) ∧ ∃ b, c (S.hout nm d) = [b]) :
    sumCol T.alphabet.dim word (S.legs nm) (fun c' => (S.allDarts.map fun d => legFactor T nm S ws word σ d c').prod) c =
      (S.allDarts.map fun d => cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
        cornerOut T (S.shOf d) (S.colOf σ d) ((c (S.hout nm d)).headD 0)).prod := by
  have nd := good.darts
  let blocks : List (List ℕ × ((ℕ → List ℕ) → K')) := S.allDarts.map fun d =>
    (if S.isFirst d then [] else [nm 4 d],legFactor T nm S ws word σ d)
  have flat : blocks.flatMap Prod.fst = S.legs nm := by
    simp only [blocks,List.flatMap_map]
    exact S.legs_eq nd
  have legsNd : (S.legs nm).Nodup := (List.nodup_append.mp (S.shared_nodup nm good.inj nd)).1
  -- a leg is not a host ribbon
  have legNotHost : ∀ e ∈ S.legs nm, ∀ d ∈ S.allDarts, e ≠ S.hin d ∧ e ≠ nm 7 d ∧ e ≠ nm 8 d := by
    intro e he d hd
    obtain ⟨i,hi⟩ := S.mem_allDarts hd
    obtain ⟨v,_,d',_,rfl⟩ := S.mem_legs nm he
    refine ⟨fun h => ?_,fun h => absurd (good.inj 4 d' 7 d (by omega) (by omega) h).1 (by omega),
      fun h => absurd (good.inj 4 d' 8 d (by omega) (by omega) h).1 (by omega)⟩
    have hin_host : S.hin d ∈ S.hostsOut nm := by
      rcases List.mem_cons.mp hi with h' | h'
      · exact h' ▸ (good.hinShared _ (List.getElem_mem _)).1
      · exact (good.hinShared _ (List.getElem_mem _)).2 d h'
    obtain ⟨w,_,h' | ⟨d'',_,h'⟩⟩ := S.mem_hostsOut nm hin_host <;> rw [← h] at h' <;>
      exact absurd (good.inj _ _ _ _ (by omega) (by omega) h').1 (by omega)
  have apart : BlocksApart blocks := by
    refine blocksApart_of_local blocks (by rw [flat]; exact legsNd) fun b hb c' e l he hb' => ?_
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    rw [flat] at he
    obtain ⟨n1,n7,n8⟩ := legNotHost e he d hd
    have n4 : nm 4 d ≠ e := by
      intro h
      subst h
      by_cases f : S.isFirst d
      · obtain ⟨v,hv,d',hd',h⟩ := S.mem_legs nm he
        have := (good.inj 4 d 4 d' (by omega) (by omega) h).2
        subst this
        rw [S.isFirst_rest nd v hv d hd'] at f
        exact Bool.false_ne_true f
      · simp [f] at hb'
    unfold legFactor
    split_ifs with f
    · simp only [Function.update_of_ne n1.symm,Function.update_of_ne n7.symm]
    · simp only [Function.update_of_ne n4]
      congr 1
      exact vertexTensor_update T.alphabet ws word c' _ e l (by
        simp only [otherCorner,cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or]
        exact ⟨n4.symm,n1,n8⟩)
  have integrand : (fun c' => (S.allDarts.map fun d => legFactor T nm S ws word σ d c').prod) =
      fun c' => (blocks.map fun b => b.2 c').prod := by
    funext c'
    simp only [blocks,List.map_map,Function.comp_def]
  rw [integrand,← flat,sumCol_prod_blocks T.alphabet.dim word blocks (by rw [flat]; exact legsNd) apart c]
  simp only [blocks,List.map_map,Function.comp_def]
  refine congrArg List.prod (List.map_congr_left fun d hd => ?_)
  obtain ⟨i,hi⟩ := S.mem_allDarts hd
  by_cases f : S.isFirst d
  · simp only [f,↓reduceIte,sumCol,legFactor,hout]
  · have restMem : d ∈ S.verts[i].rest := by
      rcases List.mem_cons.mp hi with h | h
      · rw [h] at f
        exact absurd (S.isFirst_first S.verts[i] (List.getElem_mem _)) f
      · exact h
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hosts d hd
    have hb8 : c (nm 8 d) = [b] := by simpa [hout,f] using hb
    have lf : legFactor T nm S ws word σ d = fun c' => (if c' (nm 4 d) = [S.colOf σ d] then (1 : K') else 0) *
        vertexTensor T.alphabet ws word c' (S.otherCorner T nm (S.shOf d) d) := by
      funext c'
      simp only [legFactor,f,Bool.false_eq_true,↓reduceIte]
    simp only [f,Bool.false_eq_true,↓reduceIte,hout]
    rw [lf,S.shOf_dart nd i d hi]
    rw [leg_block (T := T) (E := E) ws good S.verts[i] (List.getElem_mem _) d restMem (S.colOf σ d)
      (S.colOf_lt nd σ hd) c a b ha hb8,ha,hb8]
    rfl

end SeedPlan

end SymPlGH.Record.Direct
