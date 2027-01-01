module

public import SymPlGH.Paper.Section14PlusLiftDetached
public import SymPlGH.Paper.Section14PlusLiftNodes
public import SymPlGH.Paper.Section14PlusLiftRoot
public import SymPlGH.Paper.Section14PlusRootSimFacts

/-!
# The keyed local tensors of a detached tree at corresponding lifts (proof of Lemma 14.36)

At a detached tree on the wire `m` the expansion lists the inclusion of the wire, the equality tensor of one leg, the map
of the tree and the equality tensor of two legs (after the crossing of the colour with the string of the tree); the
disc lists the inclusion, the equality tensor of one leg and the equality tensor of two legs in its last local tensor,
then the disc of the tree. The inclusion and the equality tensor of one leg sit at the same right contexts on both
sides (the colour of the side, of permutation one, right of the equality tensor), the tree too
(`treeMap_ctxEq_detTree`), and the equality tensor of two legs is natural at every lift (`liftParts_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}
  {Nt : Fin P.R.signature.coupons → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

/-! ## The keys at one node depend on its legs only -/

section Congr

variable {leg leg' : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}

theorem legKeysAt_congr_at (h : leg i = leg' i) (j : ℕ) :
    ∀ (off : ℕ) (w : Word), legKeysAt leg i j off w = legKeysAt leg' i j off w
  | _, [] => rfl
  | off, a :: w => by simp only [legKeysAt, h, legKeysAt_congr_at h j (off + 1) w]

theorem occKeys_congr_at (h : leg i = leg' i) (j : ℕ) (u v : Word) : occKeys leg i j u v = occKeys leg' i j u v := by
  simp only [occKeys, legKeysAt_congr_at h]

mutual
theorem treeKeys_congr_at (h : leg i = leg' i) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), treeKeys Cat leg i s t j = treeKeys Cat leg' i s t j
  | .equality cs, j => by rw [treeKeys, treeKeys, forestKeys_congr_at h s cs j]
  | .crossing _ _ _ c, j => by rw [treeKeys, treeKeys, treeKeys_congr_at h s c j]
  | .readout _ k _ d, j => by rw [treeKeys, treeKeys, occKeys_congr_at h]
  | .corner _, j => by rw [treeKeys, treeKeys]

theorem forestKeys_congr_at (h : leg i = leg' i) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), forestKeys Cat leg i s cs j = forestKeys Cat leg' i s cs j
  | .nil, j => by rw [forestKeys, forestKeys]
  | .cons t .nil, j => by rw [forestKeys, forestKeys, treeKeys_congr_at h s t j]
  | .cons t (.cons t' rest), j => by
      rw [forestKeys.eq_def, forestKeys.eq_def (leg := leg')]
      dsimp only
      rw [occKeys_congr_at h, treeKeys_congr_at h s t (j + 1), forestKeys_congr_at h s (.cons t' rest)]
end

theorem occAt_congr (h : leg i = leg' i) (j : ℕ) (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Cat.occAt ws0 leg i j k u v = Cat.occAt ws0 leg' i j k u v := by
  simp only [PlusCatalogue.occAt, h]

end Congr

/-! ## Profiles of the pieces -/

@[simp] theorem vprof_identity (p : ℕ × Bool) : vprof X 𝐖 σ (.identity p : CExpr P.R.signature) = [] := rfl
@[simp] theorem vprof_cup (p : ℕ × Bool) : vprof X 𝐖 σ (.cup p : CExpr P.R.signature) = [] := rfl
@[simp] theorem vprof_idPorts (ps : List (ℕ × Bool)) : vprof X 𝐖 σ (Cat.idPorts ws0 ps) = [] :=
  vprof_nil (pvc_idPorts ps)
@[simp] theorem vprof_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : vprof X 𝐖 σ (Cat.crossLeft ws0 s c ps) = [] :=
  vprof_nil (plusVarCount_crossLeft _ _ _ _ _)

theorem length_vprof (c : CExpr P.R.signature) : (vprof X 𝐖 σ c).length = plusVarCount c := by
  rw [vprof, List.length_zip, ← length_leaves_cctx, Nat.min_self, plusVarCount_eq_length]

theorem not_occ_readsAt {lg : ℕ → Letter → CExpr P.R.signature}
    (h : ∀ o a, ∀ lf ∈ plusVarLeaves (lg o a), isOccLeaf lf = false) :
    ∀ (off : ℕ) (w : Word), ∀ lf ∈ plusVarLeaves (Cat.readsAt ws0 lg off w), isOccLeaf lf = false
  | _, [], lf, hlf => by simp [PlusCatalogue.readsAt, plusVarLeaves] at hlf
  | off, a :: w, lf, hlf => by
      simp only [PlusCatalogue.readsAt, plusVarLeaves, List.mem_append] at hlf
      rcases hlf with hlf | hlf
      · exact h off a lf hlf
      · exact not_occ_readsAt h (off + 1) w lf hlf

/-- **The only local tensor of a local tensor with its legs** is its coupon, when the pieces on the legs have none. -/
theorem occ_leaf_wrapOcc {lg : ℕ → Letter → CExpr P.R.signature}
    (h : ∀ o a, ∀ lf ∈ plusVarLeaves (lg o a), isOccLeaf lf = false) {k : Fin P.R.signature.coupons} {u v : Word}
    {lf : CExpr P.R.signature} (hlf : lf ∈ plusVarLeaves (Cat.wrapOcc ws0 lg k u v)) (ho : isOccLeaf lf = true) :
    lf = .occ k := by
  simp only [PlusCatalogue.wrapOcc, plusVarLeaves, List.mem_append, List.mem_singleton] at hlf
  rcases hlf with hlf | hlf | hlf
  · rw [not_occ_readsAt h _ _ lf hlf] at ho; cases ho
  · exact hlf
  · rw [not_occ_readsAt h _ _ lf hlf] at ho; cases ho

/-! ## The node -/

section Node

variable (K : RecordKit) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)

set_option maxHeartbeats 4000000 in
/-- **A detached tree**: the parts of the node (its disc) have their keyed local tensors at the lifts of the
expansion; the equality tensor of two legs, which sits at other right contexts on the two sides, is natural at every
lift. -/
theorem liftParts_detached (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i : ℕ) (t : RTree) (w : ℕ)
    (hL : legT i = legD i) (hB : Backward ws0) (hb : t.NodesBelow ws0.length)
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hlegW : ∀ j o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (legD i j o a) = [X.letterOf a])
    (hlegO : ∀ j o a, ∀ lf ∈ plusVarLeaves (legD i j o a), isOccLeaf lf = false)
    (hA : ∀ s, σ (X.letterOf (Cat.colourLetter s false)) = 1)
    (hNt : ∀ s k, Cat.eqTwo s = some k → Nt k) :
    LiftParts Cat ws0 X σ F Nt (Cat.nodePlus ws0 legT K legs env i (.detached t w))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.detached t w))
      (nodeParts Cat ws0 legD K legs G penv i (.detached t w))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.detached t w)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  generalize (K.detached t ws0 w).src = src
  match src with
  | [] => exact liftParts_none _ _ _
  | _ :: _ :: _ => exact liftParts_none _ _ _
  | [m] =>
    simp only
    cases hΔ : detachedDisc Cat ws0 legD i m t G with
    | none => exact liftParts_none _ _ _
    | some Δ =>
    refine liftParts_discParts' fun x₀ hx => ?_
    set s := Cat.side m with hs
    simp only [occAt_congr hL] at hx
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨incl, hincl, one, hone, ⟨tm1, tm2⟩, htm, two, htwo, l, -, rfl⟩ := hx
    unfold detachedDisc at hΔ
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨incl', hincl', one', hone', ⟨dt1, dt2⟩, hdt, two', htwo', rfl⟩ := hΔ
    rw [← hs] at hincl' hone' hdt htwo'
    rw [hincl] at hincl'; obtain rfl := Option.some.inj hincl'
    rw [hone] at hone'; obtain rfl := Option.some.inj hone'
    obtain ⟨hj, hctx⟩ := treeMap_ctxEq_detTree hL hB hpws hwl hlegW s (hA s) t 2 G htm hdt hb
    subst hj
    rw [htwo] at htwo'; obtain rfl := Option.some.inj htwo'
    obtain ⟨hcT, hjT⟩ := plusVarCount_treeMap Cat ws0 legT i s t 2 htm
    rw [ctxEq_iff_vprof] at hctx
    -- the keys
    have hnd := (detKeys_ok Cat legT i m t).1
    simp only [detTopKeys, ← hs] at hnd ⊢
    rw [← hjT] at hnd ⊢
    simp only [occKeys_congr_at hL, treeKeys_congr_at (Cat := Cat) hL] at hnd ⊢
    rw [treeKeys_congr_at (Cat := Cat) hL] at hcT
    have hjD : (treeKeys Cat legD i s t 2).2 = tm2 := by rw [← treeKeys_congr_at (Cat := Cat) hL]; exact hjT.symm
    simp only [hjD] at hnd ⊢
    set KI := occKeys legD i 0 (Cat.wl m) [Cat.colourLetter s true, Cat.colourLetter s false]
    set KO := occKeys legD i 1 [] [Cat.colourLetter s false]
    set KT := (treeKeys Cat legD i s t 2).1
    set KW := occKeys legD i tm2 [Cat.colourLetter s true, Cat.colourLetter s false] []
    have hlI : KI.length = (vprof X 𝐖 σ incl).length := by
      rw [length_vprof, plusVarCount_occAt Cat ws0 hincl]
    have hlO : KO.length = (vprof X 𝐖 σ one).length := by
      rw [length_vprof, plusVarCount_occAt Cat ws0 hone]
    have hlT : KT.length = (vprof X 𝐖 σ tm1).length := by rw [length_vprof, hcT]
    have hlW : KW.length = (vprof X 𝐖 σ two).length := by
      rw [length_vprof, plusVarCount_occAt Cat ws0 htwo]
    have hI0 : wordPerm σ (CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 []))) = 1 := by
      rw [show Section14Composite.leafPorts Cat ws0 [] = [] from rfl, ctgt_idPorts_nil]; rfl
    have hAp := wordPerm_colourPort (X := X) (ws0 := ws0) (σ := σ) (c := false) (hA s)
    refine ctxLiftRel_of_zip hnd fun key lf g hmem hocc => ?_
    simp only [Disc.term, Body.term, flatten, topPiece, vprof_comp, vprof_tensor, vprof_identity, vprof_cup,
      vprof_idPorts, vprof_crossLeft, List.map_nil, List.nil_append, List.append_nil, List.map_append, hAp,
      map_pshift_one, hI0, map_pshift_map_pshift, List.append_assoc] at hmem ⊢
    rw [← hctx.2] at hmem
    rw [List.zip_append hlI, List.zip_append hlO, List.zip_append hlT]
    rw [List.zip_append hlI, List.zip_append hlO, List.zip_append (by simp [hlW])] at hmem
    simp only [List.mem_append] at hmem ⊢
    rcases hmem with h | h | h | h
    · exact ⟨g, Or.inl h, Or.inl rfl⟩
    · exact ⟨g, Or.inr (Or.inl h), Or.inl rfl⟩
    · obtain ⟨h₀, hm₀, -⟩ := mem_zip_map_pshift h
      refine ⟨_, Or.inr (Or.inr (Or.inr (mem_zip_pshift _ hm₀))), Or.inr ?_⟩
      unfold PlusCatalogue.occAt at htwo
      obtain ⟨k₂, hk₂, rfl⟩ := Option.map_eq_some_iff.mp htwo
      exact ⟨k₂, occ_leaf_wrapOcc (hlegO tm2) (leaf_mem_of_zip hm₀) hocc, hNt s k₂ hk₂⟩
    · exact ⟨g, Or.inr (Or.inr (Or.inl h)), Or.inl rfl⟩

end Node

/-! ## At a record -/

section Record

variable (Cat) (K : RecordKit) (r : Record) (cands : Bool → List Letter) (σ F Nt)

local notation "𝐋" => r.exprLegs K
local notation "𝐥𝐓" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐥𝐃" => Record.discLeg Cat K r
local notation "𝐫𝐃" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => (Cat.plusFrom r.program 𝐥𝐓 K 𝐋 0 [] r.exprs).getD j none
local notation "𝐤𝐓" => fun j => (textKeysFrom Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' Cat K cands r
local notation "𝐤𝐃" => fun j => (discKeysFrom Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 (Record.partsEnv' Cat K cands r) 0 []
  r.exprs).getD j ⟨[], [], []⟩

/-- **The legs of the discs read one letter each.** -/
theorem discLeg_ctgt (i j o : ℕ) (a : Letter) (ha : a ∈ Cat.letters) :
    CExpr.ctgt P.X (Cat.plusProgram r.program) (𝐥𝐃 i j o a) = [P.X.letterOf a] := by
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [CExpr.ctgt, portWordAt, Cat.word_leafAddr _ a ha]

/-- **The legs of the discs carry no local tensor.** -/
theorem discLeg_noOcc (i j o : ℕ) (a : Letter) : ∀ lf ∈ plusVarLeaves (𝐥𝐃 i j o a), isOccLeaf lf = false := by
  unfold Record.discLeg PlusCatalogue.stdLegS PlusCatalogue.stdLeg
  split_ifs <;> simp [plusVarLeaves, isOccLeaf]

/-- **At a detached tree of a record** the parts of the node in the family with seams have their keyed local tensors
at the lifts of the expansion. -/
theorem liftParts_detached_at (hB : Backward r.program) (hbel : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps)) (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hA : ∀ s, σ (P.X.letterOf (Cat.colourLetter s false)) = 1) (hNt : ∀ s k, Cat.eqTwo s = some k → Nt k)
    {u : ℕ} {t : RTree} {w : ℕ} (hu : r.exprs[u]? = some (.detached t w)) :
    LiftParts Cat r.program P.X σ F Nt ((𝐞𝐓) u) ((𝐤𝐓) u) (𝐩𝐃 u) ((𝐤𝐃) u) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨-, hgT⟩ := fold_getD none (fun env i e => Cat.nodePlus r.program 𝐥𝐓 K 𝐋 env i e)
    (fun i acc es => Cat.plusFrom r.program 𝐥𝐓 K 𝐋 i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgK⟩ := fold_getD [] (fun env i e => nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) env i e)
    (fun i acc es => textKeysFrom Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) i acc es) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgP⟩ := fold_getD ⟨none, none, none⟩ (fun env i e => nodePartsWith Cat r.program 𝐥𝐃 K 𝐋
      (Record.gapPlan Cat K r) (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) env i e)
    (fun i acc es => partsFromWith Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r)
      (rotMapDisc' Cat r.program 𝐥𝐃 cands K 𝐋) i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl) r.exprs 0 [] rfl
  obtain ⟨-, hgD⟩ := fold_getD ⟨[], [], []⟩ (fun env i e => nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 env i e)
    (fun i acc es => discKeysFrom Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 i acc es) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    r.exprs 0 [] rfl
  obtain ⟨e1, -, hT⟩ := hgT u hlt
  obtain ⟨e2, -, hK⟩ := hgK u hlt
  obtain ⟨e3, -, hP⟩ := hgP u hlt
  obtain ⟨e4, -, hD⟩ := hgD u hlt
  simp only [Nat.zero_add] at hT hK hP hD
  rw [hget] at hT hK hP hD
  have eT : (𝐞𝐓) u = Cat.nodePlus r.program 𝐥𝐓 K 𝐋 e1 u (.detached t w) := hT
  have eK : (𝐤𝐓) u = nodeTextKeys Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) e2 u (.detached t w) := hK
  have eP : 𝐩𝐃 u = nodeParts Cat r.program 𝐥𝐃 K 𝐋 (Record.gapPlan Cat K r) e3 u (.detached t w) := hP
  have eD : (𝐤𝐃) u = nodeDiscKeys Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 𝐩𝐃 e4 u (.detached t w) := hD
  rw [eT, eK, eP, eD]
  have hL : 𝐥𝐓 u = 𝐥𝐃 u := funext fun j => funext fun o => funext fun a =>
    runLeg_eq_discLeg_of_ne (Cat := Cat) (K := K) (r := r) hu (fun _ _ _ _ h => by cases h) j o a
  exact liftParts_detached K 𝐥𝐓 𝐥𝐃 𝐋 (Record.gapPlan Cat K r) (rotTextKeys Cat r.program 𝐋) 𝐫𝐃 e1 e3 e2 e4 u t w
    hL hB (hbel _ (List.mem_of_getElem? hu)) hpws hwl (fun j o a ha => discLeg_ctgt Cat K r u j o a ha)
    (fun j o a => discLeg_noOcc Cat K r u j o a) hA hNt

end Record

end SymPlGH.Paper.Section14Record
