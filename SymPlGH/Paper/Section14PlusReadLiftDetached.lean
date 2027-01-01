module

public import SymPlGH.Paper.Section14PlusReadLiftWraps
public import SymPlGH.Paper.Section14PlusLiftDetachedNode
public import SymPlGH.Paper.Section14PlusDetachedStepAt

/-!
# The keyed readers of a detached tree at corresponding lifts (proof of Lemma 14.36)

At a detached tree the inclusion, the equality tensor of one leg and the tree sit at the same right contexts in the
expansion and in the disc (`treeMap_ctxEq_detTree`), so their keyed readers sit at the same lifts; the equality tensor
of two legs carries the identity on its colour legs in the discs (`discLeg_two`), so it has no readers.

* `readRel_of_zip`: keyed readers at the same lifts from the keyed profiles;
* `readParts_detached`, `readParts_detached_at`: the step at a detached tree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

section Profiles

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}
  {H : Type} [Group H] {σ : Fin n → H} {F : PlusVarKey → Prop}

/-- **Keyed readers at the same lifts from the keyed profiles**: every keyed reader of the profile of the second
expression is keyed in the profile of the first with the same permutation; the keys of the first are distinct. -/
theorem readRel_of_zip {x y : CExpr S} {k l : List PlusVarKey} (hk : k.Nodup)
    (h : ∀ key lf g, (key, (lf, g)) ∈ l.zip (vprof X ws σ y) → isOccLeaf lf = false →
      ∃ g', (key, (lf, g')) ∈ k.zip (vprof X ws σ x) ∧ g = g') :
    CtxReadRel X ws σ F 1 x k y l := by
  intro m m' key hm hm' hlm hkm _ ho
  have hmy : m < (plusVarLeaves y).length := by rw [← plusVarCount_eq_length]; exact hm
  set lf := (plusVarLeaves y)[m] with hlf
  have hocc : isOccLeaf lf = false := by
    rw [cocc_eq_leaves, List.getElem?_map, List.getElem?_eq_getElem hmy] at ho
    simpa using ho
  have hcy : ((CExpr.cctx X ws y).map (wordPerm σ))[m]? = some (wordPerm σ ((CExpr.cctx X ws y).getD m [])) := by
    rw [List.getElem?_map, List.getD_eq_getElem _ _ (by rw [length_cctx]; exact hm),
      List.getElem?_eq_getElem (by rw [length_cctx]; exact hm)]
    rfl
  have hmem : (key, (lf, wordPerm σ ((CExpr.cctx X ws y).getD m []))) ∈ l.zip (vprof X ws σ y) := by
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    refine ⟨hlm, ?_⟩
    rw [vprof, List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem hmy, hcy⟩
  obtain ⟨g', hg', hor⟩ := h _ _ _ hmem hocc
  obtain ⟨m'', hm''⟩ := List.mem_iff_getElem?.mp hg'
  rw [List.getElem?_zip_eq_some] at hm''
  obtain ⟨hk'', hv''⟩ := hm''
  rw [vprof, List.getElem?_zip_eq_some] at hv''
  obtain ⟨-, hcx⟩ := hv''
  obtain rfl := nodup_getElem?_inj hk hkm hk''
  have hcx' : ((CExpr.cctx X ws x).map (wordPerm σ))[m']? = some (wordPerm σ ((CExpr.cctx X ws x).getD m' [])) := by
    rw [List.getElem?_map, List.getD_eq_getElem _ _ (by rw [length_cctx]; exact hm'),
      List.getElem?_eq_getElem (by rw [length_cctx]; exact hm')]
    rfl
  rw [hcx'] at hcx
  obtain rfl := Option.some.inj hcx
  rw [hor, one_mul]

end Profiles

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H} {F : PlusVarKey → Prop}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

theorem leaves_readsAt_of_nil {lg : ℕ → Letter → CExpr P.R.signature} (h : ∀ o a, plusVarLeaves (lg o a) = []) :
    ∀ (off : ℕ) (w : Word), plusVarLeaves (Cat.readsAt ws0 lg off w) = []
  | _, [] => by simp [PlusCatalogue.readsAt, plusVarLeaves]
  | off, a :: w => by
      simp only [PlusCatalogue.readsAt, plusVarLeaves, h, leaves_readsAt_of_nil h (off + 1) w, List.append_nil]

/-- **The only variable of a local tensor with its legs** is its coupon, when the pieces on the legs have no
variables. -/
theorem occ_leaf_wrapOcc_nil {lg : ℕ → Letter → CExpr P.R.signature} (h : ∀ o a, plusVarLeaves (lg o a) = [])
    {k : Fin P.R.signature.coupons} {u v : Word} {lf : CExpr P.R.signature}
    (hlf : lf ∈ plusVarLeaves (Cat.wrapOcc ws0 lg k u v)) : isOccLeaf lf = true := by
  simp only [PlusCatalogue.wrapOcc, plusVarLeaves, leaves_readsAt_of_nil h, List.nil_append, List.append_nil,
    List.mem_singleton] at hlf
  subst hlf
  rfl

/-! ## The node -/

section Node

variable (K : RecordKit) (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)

set_option maxHeartbeats 4000000 in
/-- **A detached tree**: the parts of the node (its disc) have their keyed readers at the lifts of the expansion; the
equality tensor of two legs, which sits at other right contexts on the two sides, has no readers on its legs. -/
theorem readParts_detached (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) (i : ℕ) (t : RTree) (w : ℕ)
    (hL : legT i = legD i) (hB : Backward ws0) (hb : t.NodesBelow ws0.length)
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hlegW : ∀ j o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (legD i j o a) = [X.letterOf a])
    (hA : ∀ s, σ (X.letterOf (Cat.colourLetter s false)) = 1)
    (hTwo : ∀ m, (K.detached t ws0 w).src = [m] → ∀ o a,
      plusVarLeaves (legD i (treeKeys Cat legD i (Cat.side m) t 2).2 o a) = []) :
    ReadParts Cat ws0 X σ F (Cat.nodePlus ws0 legT K legs env i (.detached t w))
      (nodeTextKeys Cat ws0 legT K rotT envK i (.detached t w))
      (nodeParts Cat ws0 legD K legs G penv i (.detached t w))
      (nodeDiscKeys Cat ws0 legD K legs rotD penv envKP i (.detached t w)) := by
  simp only [PlusCatalogue.nodePlus, nodeTextKeys, nodeParts, nodeDiscKeys]
  generalize hsrc : (K.detached t ws0 w).src = src
  match src with
  | [] => exact readParts_none _ _ _
  | _ :: _ :: _ => exact readParts_none _ _ _
  | [m] =>
    simp only
    cases hΔ : detachedDisc Cat ws0 legD i m t G with
    | none => exact readParts_none _ _ _
    | some Δ =>
    refine readParts_discParts' fun x₀ hx => ?_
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
    refine readRel_of_zip hnd fun key lf g hmem hocc => ?_
    simp only [Disc.term, Body.term, flatten, topPiece, vprof_comp, vprof_tensor, vprof_identity, vprof_cup,
      vprof_idPorts, vprof_crossLeft, List.map_nil, List.nil_append, List.append_nil, List.map_append, hAp,
      map_pshift_one, hI0, map_pshift_map_pshift, List.append_assoc] at hmem ⊢
    rw [← hctx.2] at hmem
    rw [List.zip_append hlI, List.zip_append hlO, List.zip_append hlT]
    rw [List.zip_append hlI, List.zip_append hlO, List.zip_append (by simp [hlW])] at hmem
    simp only [List.mem_append] at hmem ⊢
    rcases hmem with h | h | h | h
    · exact ⟨g, Or.inl h, rfl⟩
    · exact ⟨g, Or.inr (Or.inl h), rfl⟩
    · obtain ⟨h₀, hm₀, -⟩ := mem_zip_map_pshift h
      exfalso
      unfold PlusCatalogue.occAt at htwo
      obtain ⟨k₂, -, rfl⟩ := Option.map_eq_some_iff.mp htwo
      have hT2 := hTwo m hsrc
      rw [← hs, hjD] at hT2
      rw [occ_leaf_wrapOcc_nil hT2 (leaf_mem_of_zip hm₀)] at hocc
      cases hocc
    · exact ⟨g, Or.inr (Or.inr (Or.inl h)), rfl⟩

end Node

section Record

variable (Cat) (K : RecordKit) (r : Record) (cands : Bool → List Letter) (σ F)

local notation "𝐋" => r.exprLegs K
local notation "𝐥𝐓" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)
local notation "𝐥𝐃" => Record.discLeg Cat K r
local notation "𝐫𝐃" => rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI
local notation "𝐞𝐓" => fun j => (Cat.plusFrom r.program 𝐥𝐓 K 𝐋 0 [] r.exprs).getD j none
local notation "𝐤𝐓" => fun j => (textKeysFrom Cat r.program 𝐥𝐓 K (rotTextKeys Cat r.program 𝐋) 0 [] r.exprs).getD j []
local notation "𝐩𝐃" => Record.partsEnv' Cat K cands r
local notation "𝐤𝐃" => fun j => (discKeysFrom Cat r.program 𝐥𝐃 K 𝐋 𝐫𝐃 (Record.partsEnv' Cat K cands r) 0 []
  r.exprs).getD j ⟨[], [], []⟩

/-- **At a detached tree of a record** the parts of the node in the family with seams have their keyed readers
at the lifts of the expansion. -/
theorem readParts_detached_at (hB : Backward r.program) (hbel : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hpws : ∀ ps, Cat.Listed (Cat.pws r.program ps)) (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hA : ∀ s, σ (P.X.letterOf (Cat.colourLetter s false)) = 1)
    {u : ℕ} {t : RTree} {w : ℕ} (hu : r.exprs[u]? = some (.detached t w)) :
    ReadParts Cat r.program P.X σ F ((𝐞𝐓) u) ((𝐤𝐓) u) (𝐩𝐃 u) ((𝐤𝐃) u) := by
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
  exact readParts_detached K 𝐥𝐓 𝐥𝐃 𝐋 (Record.gapPlan Cat K r) (rotTextKeys Cat r.program 𝐋) 𝐫𝐃 e1 e3 e2 e4 u t w
    hL hB (hbel _ (List.mem_of_getElem? hu)) hpws hwl (fun j o a ha => discLeg_ctgt Cat K r u j o a ha)
    hA (fun m hm o a => by
      rw [treeKeys_snd_localWords, discLeg_two (Cat := Cat) (K := K) (r := r) hu hm]; rfl)

end Record

end SymPlGH.Paper.Section14Record
