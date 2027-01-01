module

public import SymPlGH.Even.Direct.Seed.SeedLegs

/-!
# The value of the seed drawing

Lemma 14.3: the value of the network `N(G)` is
`V(G) = ∑_σ ∏_v β^(m_v) f_v(σ_v) ∏_(E_-) K ∏_F τ_F(σ)`. For the seed drawing of a plan whose
host ribbons close into the black faces (`SeedPlan.Cycles`) and whose dropped letters are joined in
pairs by the edges of `E_-` (`SeedPlan.Pairing`), the contraction is the sum over one colour per
vertex of the vertex constants, the overlaps of consecutive corners of every black face, and the
edge contractions (`SeedPlan.value`).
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

variable (nm S) in
/-- **The host ribbons close into the black faces**: `nx` permutes the black darts and the corner
of `nx d` reads the host ribbon written after the corner (or the fringe leaf) of `d`. -/
structure Cycles (nx : ℕ → ℕ) : Prop where
  perm : (S.allDarts.map nx).Perm S.allDarts
  link : ∀ d ∈ S.allDarts, S.hin (nx d) = S.hout nm d

variable (S) in
/-- **The edges of `E_-` pair the black darts**: every black dart is the dart before the white
angle of exactly one edge, at its end on the shore R (first) or L (second). -/
structure Pairing : Prop where
  perm : (S.edges.flatMap fun e => [e.1,e.2]).Perm S.allDarts
  shoreR : ∀ e ∈ S.edges, S.shOf e.1 = true
  shoreL : ∀ e ∈ S.edges, S.shOf e.2 = false

/-- The host outputs are the host outputs of the darts. -/
theorem hostsOut_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) : S.hostsOut nm = S.allDarts.map (S.hout nm) := by
  rw [hostsOut,allDarts,List.map_flatMap]
  refine List.flatMap_congr fun v hv => ?_
  simp only [SeedVertex.darts,List.map_cons,hout,S.isFirst_first v hv,↓reduceIte]
  congr 1
  exact List.map_congr_left fun d hd => by simp [hout,S.isFirst_rest nd v hv d hd]

/-- The drops are the drops of the darts. -/
theorem drops_eq (nd : (S.verts.flatMap SeedVertex.darts).Nodup) : S.drops nm = S.allDarts.map (S.dropOf nm) := by
  rw [drops,allDarts,List.map_flatMap]
  refine List.flatMap_congr fun v hv => ?_
  rw [tailDrops_eq_map nm v.first v.rest ((List.nodup_flatMap.mp nd).1 v hv)]
  exact List.map_congr_left fun d hd => (S.dropOf_dart nd v hv d hd).symm

/-- The drop of a dart carries the strand word of grade one. -/
theorem dropWord_dart (good : S.Good T E nm word) {d : ℕ} (hd : d ∈ S.allDarts) :
    word (S.dropOf nm d) = E.str (S.shOf d) 1 := by
  obtain ⟨i,hi⟩ := S.mem_allDarts hd
  have nd := good.darts
  have mem : S.dropOf nm d ∈ tailDrops nm S.verts[i].first S.verts[i].rest := by
    have hv : S.verts[i] ∈ S.verts := List.getElem_mem _
    rw [tailDrops_eq_map nm S.verts[i].first S.verts[i].rest ((List.nodup_flatMap.mp nd).1 _ hv)]
    exact List.mem_map.mpr ⟨d,hi,(S.dropOf_dart nd _ hv d hi).symm⟩
  rw [S.shOf_dart nd i d hi]
  exact tailWords_drops T E nm word _ _ _ _ rfl (good.wTail _ (List.getElem_mem _)) _ mem

/-- The host input of a dart is a host output. -/
theorem hin_host (good : S.Good T E nm word) {d : ℕ} (hd : d ∈ S.allDarts) : S.hin d ∈ S.hostsOut nm := by
  obtain ⟨i,hi⟩ := S.mem_allDarts hd
  rcases List.mem_cons.mp hi with h | h
  · exact h ▸ (good.hinShared _ (List.getElem_mem _)).1
  · exact (good.hinShared _ (List.getElem_mem _)).2 d h

/-- **The value of the seed drawing** (Lemma 14.13): the contraction of the seed is the sum over
one colour per vertex of the vertex constants, the overlaps `∑_h w_d(h) u_(nx d)(h)` of consecutive
corners of the black faces, and the contractions of the edge coupons with the class vectors. -/
theorem value (good : S.Good T E nm word) (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing)
    (more : WordProgram) (hws : ws = E.fixedWords ++ more) (c0 : ℕ → List ℕ) :
    sumCol T.alphabet.dim word (S.ribbons nm) (nodeProd T ws word (S.nodes T E nm)) c0 =
      ∑ σ : Fin S.verts.length → Fin T.q, (∏ i, vertexConst T E S.verts[i] (σ i).val) *
        ((S.allDarts.map fun d => ∑ h : Fin T.q, cornerOut T (S.shOf d) (S.colOf σ d) h.val *
            cornerIn T (S.shOf (nx d)) (S.colOf σ (nx d)) h.val).prod *
          (S.edges.map fun e => sumOver T.alphabet.dim (E.str true 1) fun l =>
              sumOver T.alphabet.dim (E.str false 1) fun l' =>
            E.vec true 1 (S.colOf σ e.1) l * E.edge.eval T.alphabet E.fixedWords (l ++ l') [] *
              E.vec false 1 (S.colOf σ e.2) l').prod) := by
  have nd := good.darts
  have sharedNd := S.shared_nodup nm good.inj nd
  rw [S.value_sigma T E nm ws word good more hws c0]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (fun c => nodeProd T ws word (S.others T nm ++ S.edgeNodes T E nm) c *
      ∏ i, S.gadgetTerm T E nm S.verts[i] (σ i).val c) = _ from funext (S.integrand_eq nd more hws σ),
    sumCol_const_mul]
  congr 1
  -- order the shared ribbons: hosts and drops outside, legs inside
  have perm : (S.shared nm).Perm ((S.hostsOut nm ++ S.drops nm) ++ S.legs nm) := List.perm_append_comm
  rw [sumCol_perm T.alphabet.dim word perm sharedNd,sumCol_append]
  have outerNd : (S.hostsOut nm ++ S.drops nm).Nodup := (List.nodup_append.mp (perm.nodup_iff.mp sharedNd)).1
  -- the drop factors read drops only, the corners hosts only
  have dropRead : ∀ e ∈ S.hostsOut nm ++ S.legs nm, ∀ d ∈ S.allDarts, e ≠ S.dropOf nm d := by
    intro e he d hd h
    have dropIn : S.dropOf nm d ∈ S.drops nm := by rw [S.drops_eq nd]; exact List.mem_map_of_mem hd
    have nd' := sharedNd
    simp only [SeedPlan.shared] at nd'
    rcases List.mem_append.mp he with he | he
    · exact (List.nodup_append.mp (List.nodup_append.mp nd').2.1).2.2 e he e (h ▸ dropIn) rfl
    · exact (List.nodup_append.mp nd').2.2 e he e (List.mem_append_right _ (h ▸ dropIn)) rfl
  have dropsIndep : Indep (fun c => (S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod
      *
      (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c (S.dropOf nm e.1) ++ c (S.dropOf nm e.2)) []).prod)
      (S.hostsOut nm ++ S.legs nm) := by
    intro c e l he
    have edgeDarts : ∀ p ∈ S.edges, p.1 ∈ S.allDarts ∧ p.2 ∈ S.allDarts := fun p hp =>
      ⟨pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩),
        pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
    refine congrArg₂ (· * ·) ?_ ?_
    · exact congrArg List.prod (List.map_congr_left fun d hd => by
        rw [Function.update_of_ne (dropRead e he d hd).symm])
    · exact congrArg List.prod (List.map_congr_left fun p hp => by
        rw [Function.update_of_ne (dropRead e he p.1 (edgeDarts p hp).1).symm,
          Function.update_of_ne (dropRead e he p.2 (edgeDarts p hp).2).symm])
  have edgeDarts : ∀ p ∈ S.edges, p.1 ∈ S.allDarts ∧ p.2 ∈ S.allDarts := fun p hp =>
    ⟨pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self⟩),
      pairing.perm.subset (List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩
  have houtIn : ∀ d ∈ S.allDarts, S.hout nm d ∈ S.hostsOut nm := fun d hd => by
    rw [S.hostsOut_eq nd]; exact List.mem_map_of_mem hd
  -- the sum over the legs, at every assignment of the hosts and drops
  rw [sumCol_congr T.alphabet.dim word _ outerNd _
    (fun c => (S.allDarts.map fun d => cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
        cornerOut T (S.shOf d) (S.colOf σ d) ((c (S.hout nm d)).headD 0)).prod *
      ((S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod *
        (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c (S.dropOf nm e.1) ++ c (S.dropOf nm e.2))
            []).prod))
    c0 (fun c valid _ => by
      have hosts : ∀ d ∈ S.allDarts, (∃ a, c (S.hin d) = [a]) ∧ ∃ b, c (S.hout nm d) = [b] := by
        intro d hd
        obtain ⟨a,ha,_⟩ := valid_single T.alphabet.dim ((good.hostWord (S.hin_host good hd)) ▸
          valid _ (List.mem_append_left _ (S.hin_host good hd)))
        obtain ⟨b,hb,_⟩ := valid_single T.alphabet.dim ((good.hostWord (houtIn d hd)) ▸
          valid _ (List.mem_append_left _ (houtIn d hd)))
        exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      rw [show (fun c' => (S.allDarts.map fun d => legFactor T nm S ws word σ d c').prod *
          ((S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c' (S.dropOf nm d))).prod *
            (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c' (S.dropOf nm e.1) ++ c' (S.dropOf nm e.2))
                []).prod)) =
          fun c' => ((S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c' (S.dropOf nm d))).prod *
            (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c' (S.dropOf nm e.1) ++ c' (S.dropOf nm e.2))
                []).prod) *
            (S.allDarts.map fun d => legFactor T nm S ws word σ d c').prod from funext fun _ => mul_comm _ _]
      rw [sumCol_mul_left T.alphabet.dim word _ _ _ (fun c' e l he => dropsIndep c' e l (List.mem_append_right _ he)) c,
        S.sum_legs (E := E) good σ c hosts]
      ring)]
  -- hosts and drops separate
  have cornerIndep : Indep (fun c => (S.allDarts.map fun d =>
      cornerIn T (S.shOf d) (S.colOf σ d) ((c (S.hin d)).headD 0) *
      cornerOut T (S.shOf d) (S.colOf σ d) ((c (S.hout nm d)).headD 0)).prod) (S.drops nm) := by
    intro c e l he
    have away : ∀ d ∈ S.allDarts, S.hin d ≠ e ∧ S.hout nm d ≠ e := fun d hd =>
      ⟨fun h => (List.nodup_append.mp outerNd).2.2 _ (S.hin_host good hd) e he h,
        fun h => (List.nodup_append.mp outerNd).2.2 _ (houtIn d hd) e he h⟩
    exact congrArg List.prod (List.map_congr_left fun d hd => by
      rw [Function.update_of_ne (away d hd).1,Function.update_of_ne (away d hd).2])
  rw [sumCol_mul_split T.alphabet.dim word _ _ _ _ cornerIndep
    (fun c e l he => dropsIndep c e l (List.mem_append_left _ he))
    (fun e he he' => (List.nodup_append.mp outerNd).2.2 e he e he' rfl) c0]
  congr 1
  · -- the host cycles
    rw [S.hostsOut_eq nd]
    exact sumCol_hostCycle word T S.allDarts (S.hout nm) S.hin nx (S.hostsOut_eq nd ▸ (List.nodup_append.mp outerNd).1)
      cyc.perm cyc.link (fun d hd => good.hostWord (houtIn d hd))
      (fun d a => cornerIn T (S.shOf d) (S.colOf σ d) a) (fun d b => cornerOut T (S.shOf d) (S.colOf σ d) b) c0
  · -- the edge pairs
    have dropsNd : (S.drops nm).Nodup := (List.nodup_append.mp outerNd).2.1
    have pairPerm : (S.drops nm).Perm (S.edges.flatMap fun e => [S.dropOf nm e.1,S.dropOf nm e.2]) := by
      rw [S.drops_eq nd]
      have := (pairing.perm.map (S.dropOf nm)).symm
      simpa [List.map_flatMap] using this
    rw [sumCol_perm T.alphabet.dim word pairPerm dropsNd]
    have vecs : ∀ c : ℕ → List ℕ, (S.allDarts.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod =
        (S.edges.map fun e => E.vec true 1 (S.colOf σ e.1) (c (S.dropOf nm e.1)) *
          E.vec false 1 (S.colOf σ e.2) (c (S.dropOf nm e.2))).prod := by
      intro c
      rw [← (pairing.perm.map fun d => E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod_eq,
        prod_map_flatMap]
      exact congrArg List.prod (List.map_congr_left fun e he => by
        simp [pairing.shoreR e he,pairing.shoreL e he])
    rw [show (fun (c : ℕ → List ℕ) => (S.allDarts.map fun d =>
        E.vec (S.shOf d) 1 (S.colOf σ d) (c (S.dropOf nm d))).prod *
        (S.edges.map fun e => E.edge.eval T.alphabet E.fixedWords (c (S.dropOf nm e.1) ++ c (S.dropOf nm e.2)) []).prod)
            =
        fun (c : ℕ → List
            ℕ) => (S.edges.map fun e => (fun (p : ℕ × ℕ) (l l' : List ℕ) => E.vec true 1 (S.colOf σ p.1) l *
          E.edge.eval T.alphabet E.fixedWords (l ++ l') [] * E.vec false 1 (S.colOf σ p.2) l') e
          (c (S.dropOf nm e.1)) (c (S.dropOf nm e.2))).prod from funext fun c => by
      rw [vecs,← List.prod_map_mul]
      exact congrArg List.prod (List.map_congr_left fun e _ => by ring)]
    refine (sumCol_pairs (K := K') T.alphabet.dim word S.edges (S.dropOf nm) (pairPerm.nodup_iff.mp dropsNd)
      (fun (p : ℕ × ℕ) (l l' : List ℕ) => E.vec true 1 (S.colOf σ p.1) l *
        E.edge.eval T.alphabet E.fixedWords (l ++ l') [] * E.vec false 1 (S.colOf σ p.2) l') c0).trans ?_
    refine congrArg List.prod (List.map_congr_left fun e he => ?_)
    rw [S.dropWord_dart good (edgeDarts e he).1,S.dropWord_dart good (edgeDarts e he).2,
      pairing.shoreR e he,pairing.shoreL e he]

end SeedPlan

end SymPlGH.Record.Direct
