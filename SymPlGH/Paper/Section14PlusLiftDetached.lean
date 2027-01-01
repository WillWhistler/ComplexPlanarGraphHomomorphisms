module

public import SymPlGH.Paper.Section14PlusLiftWraps
public import SymPlGH.Paper.Section14PlusDetachedCrossLaws
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount
public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The variables of a detached tree in the expansion and in its disc (proof of Lemma 14.36)

The **profile** of a compressed expression lists its variable leaves with the permutations of their right contexts
(`vprof`). A composite lists the profiles of its factors one after the other, a tensor product moves the profile of its
left arm by the permutation of the output word of its right arm (`vprof_comp`, `vprof_tensor`); two expressions with
output words of the same permutation have the same right contexts exactly when their profiles agree
(`ctxEq_iff_vprof`). The keyed local tensors of two expressions sit at the same lifts when every keyed local tensor of
the profile of the second is keyed in the profile of the first at the same permutation, or is a local tensor of a
coupon with the property `Nt` (`ctxLiftRel_of_zip`); the keys may come in another order.

For a detached tree, the map of a subtree in the expansion (`PlusCatalogue.treeMap`) and the term of its disc
(`detTree`) have the same right contexts (`treeMap_ctxEq_detTree`): a string crossing the branch is the wraps by the
blocks of the string (`crossWraps`), which move the right contexts by the dual of the string, as the identity of the
dual string right of the subtree does in the expansion; an equality tensor puts the further subtrees right of the
first on both sides; a listed readout carries the same local tensor, the colour of the side right of it in the disc
(a letter of permutation one).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

/-! ## Profiles -/

section Profiles

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws : WordProgram)
  {H : Type} [Group H] (σ : Fin n → H)

/-- **The profile of a compressed expression**: its variable leaves with the permutations of their right contexts. -/
def vprof (c : CExpr S) : List (CExpr S × H) :=
  (plusVarLeaves c).zip ((CExpr.cctx X ws c).map (wordPerm σ))

/-- A profile entry moved by a permutation on the left. -/
def pshift (g : H) (e : CExpr S × H) : CExpr S × H := (e.1, g * e.2)

variable {X ws σ}

theorem pshift_one : pshift (S := S) (1 : H) = id := by
  funext e; simp [pshift]

theorem map_pshift_one (L : List (CExpr S × H)) : L.map (pshift 1) = L := by
  rw [pshift_one, List.map_id]

theorem map_pshift_map_pshift (g g' : H) (L : List (CExpr S × H)) :
    (L.map (pshift g')).map (pshift g) = L.map (pshift (g * g')) := by
  rw [List.map_map]
  congr 1
  funext e
  simp [pshift, mul_assoc]

theorem length_leaves_cctx (c : CExpr S) : (plusVarLeaves c).length = ((CExpr.cctx X ws c).map (wordPerm σ)).length := by
  rw [List.length_map, length_cctx, plusVarCount_eq_length]

theorem vprof_comp (f g : CExpr S) : vprof X ws σ (.comp f g) = vprof X ws σ f ++ vprof X ws σ g := by
  simp only [vprof, plusVarLeaves, CExpr.cctx, List.map_append]
  exact List.zip_append (length_leaves_cctx f)

theorem vprof_tensor (f g : CExpr S) : vprof X ws σ (.tensor f g) =
    (vprof X ws σ f).map (pshift (wordPerm σ (CExpr.ctgt X ws g))) ++ vprof X ws σ g := by
  simp only [vprof, plusVarLeaves, CExpr.cctx, List.map_append]
  rw [List.zip_append (by rw [List.length_map, List.length_map, length_cctx, plusVarCount_eq_length])]
  congr 1
  rw [List.map_map]
  have e : (wordPerm σ ∘ fun x => x ++ CExpr.ctgt X ws g) =
      (fun h => wordPerm σ (CExpr.ctgt X ws g) * h) ∘ wordPerm σ := by
    funext x; simp [wordPerm_append]
  rw [e, ← List.map_map, List.zip_map_right]
  rfl

theorem vprof_nil {c : CExpr S} (hc : plusVarCount c = 0) : vprof X ws σ c = [] := by
  simp [vprof, leaves_nil_of_pvc hc]

theorem vprof_comp_left {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    vprof X ws σ (.comp z y) = vprof X ws σ y := by
  rw [vprof_comp, vprof_nil hz, List.nil_append]

theorem vprof_comp_right {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    vprof X ws σ (.comp y z) = vprof X ws σ y := by
  rw [vprof_comp, vprof_nil hz, List.append_nil]

theorem vprof_tensor_left {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    vprof X ws σ (.tensor z y) = vprof X ws σ y := by
  rw [vprof_tensor, vprof_nil hz, List.map_nil, List.nil_append]

theorem vprof_tensor_right {z : CExpr S} (hz : plusVarCount z = 0) (y : CExpr S) :
    vprof X ws σ (.tensor y z) = (vprof X ws σ y).map (pshift (wordPerm σ (CExpr.ctgt X ws z))) := by
  rw [vprof_tensor, vprof_nil hz, List.append_nil]

theorem unzip_vprof (c : CExpr S) :
    (vprof X ws σ c).unzip = (plusVarLeaves c, (CExpr.cctx X ws c).map (wordPerm σ)) :=
  List.unzip_zip (length_leaves_cctx c)

/-- **Two expressions with output words of the same permutation have the same right contexts** exactly when their
profiles agree. -/
theorem ctxEq_iff_vprof {y y' : CExpr S} :
    CtxEq X ws σ y y' ↔
      wordPerm σ (CExpr.ctgt X ws y) = wordPerm σ (CExpr.ctgt X ws y') ∧ vprof X ws σ y = vprof X ws σ y' := by
  constructor
  · intro e
    refine ⟨e.1, ?_⟩
    simp only [vprof, e.2.1]
    congr 1
    apply List.ext_getElem (by simp [length_cctx, e.pvc])
    intro m h1 h2
    simp only [List.length_map, length_cctx] at h1
    simp only [List.getElem_map]
    have := e.2.2 m h1
    rwa [List.getD_eq_getElem _ _ (by rw [length_cctx]; exact h1),
      List.getD_eq_getElem _ _ (by rw [length_cctx, ← e.pvc]; exact h1)] at this
  · rintro ⟨h1, h2⟩
    have hu := congrArg List.unzip h2
    rw [unzip_vprof, unzip_vprof, Prod.mk.injEq] at hu
    obtain ⟨hl, hc⟩ := hu
    refine ⟨h1, hl, fun m hm => ?_⟩
    have hm' : m < plusVarCount y' := by rw [plusVarCount_eq_length, ← hl, ← plusVarCount_eq_length]; exact hm
    have := congrArg (fun L => L[m]?) hc
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by rw [length_cctx]; exact hm),
      List.getElem?_eq_getElem (by rw [length_cctx]; exact hm')] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [List.getD_eq_getElem _ _ (by rw [length_cctx]; exact hm),
      List.getD_eq_getElem _ _ (by rw [length_cctx]; exact hm'), this]

/-! ## Keyed profiles -/

variable {F : PlusVarKey → Prop} {Nt : Fin S.coupons → Prop}

/-- **Keyed local tensors at the same lifts from the keyed profiles**: every keyed local tensor of the profile of the
second expression is keyed in the profile of the first with the same permutation, or is a local tensor of a coupon
with the property `Nt`; the keys of the first are distinct. -/
theorem ctxLiftRel_of_zip {x y : CExpr S} {k l : List PlusVarKey} (hk : k.Nodup)
    (h : ∀ key lf g, (key, (lf, g)) ∈ l.zip (vprof X ws σ y) → isOccLeaf lf = true →
      ∃ g', (key, (lf, g')) ∈ k.zip (vprof X ws σ x) ∧ (g = g' ∨ ∃ c, lf = .occ c ∧ Nt c)) :
    CtxLiftRel X ws σ F Nt 1 x k y l := by
  intro m m' key hm hm' hlm hkm _ ho
  have hmy : m < (plusVarLeaves y).length := by rw [← plusVarCount_eq_length]; exact hm
  have hmx : m' < (plusVarLeaves x).length := by rw [← plusVarCount_eq_length]; exact hm'
  set lf := (plusVarLeaves y)[m] with hlf
  have hocc : isOccLeaf lf = true := by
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
  obtain ⟨hlx, hcx⟩ := hv''
  obtain rfl := nodup_getElem?_inj hk hkm hk''
  have hcx' : ((CExpr.cctx X ws x).map (wordPerm σ))[m']? = some (wordPerm σ ((CExpr.cctx X ws x).getD m' [])) := by
    rw [List.getElem?_map, List.getD_eq_getElem _ _ (by rw [length_cctx]; exact hm'),
      List.getElem?_eq_getElem (by rw [length_cctx]; exact hm')]
    rfl
  rw [hcx'] at hcx
  obtain rfl := Option.some.inj hcx
  refine ⟨by rw [List.getElem?_eq_getElem hmy, hlx], ?_⟩
  rcases hor with e | ⟨c, hc, hn⟩
  · exact Or.inl (by rw [e, one_mul])
  · refine Or.inr ⟨⟨c, by rw [List.getElem?_eq_getElem hmy, ← hlf, hc], hn⟩, ⟨c, by rw [hlx, hc], hn⟩⟩

theorem mem_zip_map_pshift {k : List PlusVarKey} {L : List (CExpr S × H)} {g : H} {key : PlusVarKey}
    {lf : CExpr S} {h : H} (hm : (key, (lf, h)) ∈ k.zip (L.map (pshift g))) :
    ∃ h₀, (key, (lf, h₀)) ∈ k.zip L ∧ h = g * h₀ := by
  rw [List.zip_map_right, List.mem_map] at hm
  obtain ⟨⟨key', lf', h₀⟩, hmem, he⟩ := hm
  simp only [Prod.map, id, pshift, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨h₀, hmem, rfl⟩

theorem mem_zip_pshift {k : List PlusVarKey} {L : List (CExpr S × H)} (g : H) {key : PlusVarKey}
    {lf : CExpr S} {h₀ : H} (hm : (key, (lf, h₀)) ∈ k.zip L) : (key, (lf, g * h₀)) ∈ k.zip (L.map (pshift g)) := by
  rw [List.zip_map_right, List.mem_map]
  exact ⟨_, hm, rfl⟩

theorem leaf_mem_of_zip {k : List PlusVarKey} {c : CExpr S} {key : PlusVarKey} {lf : CExpr S} {h : H}
    (hm : (key, (lf, h)) ∈ k.zip (vprof X ws σ c)) : lf ∈ plusVarLeaves c :=
  (List.of_mem_zip (List.of_mem_zip hm).2).1

end Profiles

/-! ## The wraps by the blocks of a string -/

section Tree

variable {P : PlusData} {Cat : PlusCatalogue P} {ws0 : WordProgram} {X : CompressedExpansion P.R.signature}
  {H : Type} [Group H] {σ : Fin P.R.letters → H}

set_option quotPrecheck false
set_option hygiene false

/-- The program of the expansion. -/
local notation "𝐖" => Cat.plusProgram ws0
/-- The kinds of the parts. -/
local notation "𝐊" => plusKinds Cat ws0

theorem pvc_chiTerm (s : Bool) (ps : List (ℕ × Bool)) : plusVarCount (flatten Cat ws0 (chiTerm Cat ws0 s ps)) = 0 := by
  simp [chiTerm, flatten, Section14Composite.crossPiece, crossDualPiece, crossDualExpr, plusVarCount,
    plusVarCount_crossRight, plusVarCount_crossLeft, pvc_idPorts]

theorem ctgt_flatten_ident {w : Word} (hw : Cat.Listed w) :
    CExpr.ctgt X 𝐖 (flatten Cat ws0 (.ident w)) = w.map X.letterOf :=
  ctgt_idPorts_leafPorts hw

/-- **One wrap by a string round a disc** moves the right contexts of the disc by the dual of the string; its output
word is the string, the output word of the disc, and the dual string. -/
theorem crossWrap_prof (s : Bool) (ps : List (ℕ × Bool)) (D : Disc Letter (Section14Composite.Piece P))
    (hL : Cat.Listed (Cat.pws ws0 ps)) :
    vprof X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (crossWrap Cat ws0 s ps D))) =
        (vprof X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 D))).map
          (pshift (wordPerm σ ((WordNode.dualWord (Cat.pws ws0 ps)).map X.letterOf))) ∧
      wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 (crossWrap Cat ws0 s ps D)))) =
        wordPerm σ ((WordNode.dualWord (Cat.pws ws0 ps)).map X.letterOf) *
          wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 D))) *
          wordPerm σ ((Cat.pws ws0 ps).map X.letterOf) := by
  have hLd : Cat.Listed (WordNode.dualWord (Cat.pws ws0 ps)) := PlusCatalogue.listed_dual.mpr hL
  simp only [crossWrap, Disc.term]
  refine ⟨?_, ?_⟩
  · rw [flatten, vprof_comp_left (by simp [flatten, plusVarCount, pvc_idPorts, plusKinds, pvc_cupPorts]), flatten,
      vprof_comp_left (by simp [flatten, plusVarCount, pvc_idPorts, pvc_chiTerm]), flatten,
      vprof_tensor_left (by simp [flatten, pvc_idPorts]), flatten, vprof_tensor_right (by simp [flatten, pvc_idPorts]),
      dualStr_eq, ctgt_flatten_ident hLd]
  · simp only [flatten, CExpr.ctgt, wordPerm_append]
    rw [← flatten, ← flatten, dualStr_eq, ctgt_flatten_ident hLd, ctgt_flatten_ident hL]

/-- The ports of the blocks of a list of references. -/
abbrev blockPorts (ws : WordProgram) (rs : List (ℕ × Bool)) : List (ℕ × Bool) :=
  rs.map fun r => (Cat.flatAddr ws r.1, r.2)

/-- **The wraps by the blocks of a string** move the right contexts of the disc by the dual of the string of the
blocks; the output word is the string, the output word of the disc, and the dual string. -/
theorem crossWraps_prof (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (Δ : Disc Letter (Section14Composite.Piece P)),
      vprof X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 (crossWraps Cat ws0 s rs Δ))) =
          (vprof X 𝐖 σ (flatten Cat ws0 (Disc.term 𝐊 Δ))).map
            (pshift (wordPerm σ ((WordNode.dualWord (Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs))).map X.letterOf))) ∧
        wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 (crossWraps Cat ws0 s rs Δ)))) =
          wordPerm σ ((WordNode.dualWord (Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs))).map X.letterOf) *
            wordPerm σ (CExpr.ctgt X 𝐖 (flatten Cat ws0 (Disc.term 𝐊 Δ))) *
            wordPerm σ ((Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs)).map X.letterOf)
  | [], Δ => by
      refine ⟨?_, ?_⟩
      · simp [crossWraps, blockPorts, PlusCatalogue.pws, WordNode.dualWord, map_pshift_one]
      · simp [crossWraps, blockPorts, PlusCatalogue.pws, WordNode.dualWord]
  | r :: rs, Δ => by
      obtain ⟨ih1, ih2⟩ := crossWraps_prof hpws s rs Δ
      have hW : Cat.pws ws0 (blockPorts (Cat := Cat) ws0 (r :: rs)) =
          Cat.pws ws0 [(Cat.flatAddr ws0 r.1, r.2)] ++ Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs) := by
        simp [blockPorts, PlusCatalogue.pws]
      have e : crossWraps Cat ws0 s (r :: rs) Δ =
          crossWrap Cat ws0 s [(Cat.flatAddr ws0 r.1, r.2)] (crossWraps Cat ws0 s rs Δ) := rfl
      obtain ⟨h1, h2⟩ := crossWrap_prof (X := X) (σ := σ) s [(Cat.flatAddr ws0 r.1, r.2)]
        (crossWraps Cat ws0 s rs Δ) (hpws _)
      rw [e, hW, WordNode.dualWord_append]
      refine ⟨?_, ?_⟩
      · rw [h1, ih1, map_pshift_map_pshift, List.map_append, wordPerm_append]
      · rw [h2, ih2, List.map_append, List.map_append, wordPerm_append, wordPerm_append]
        simp only [mul_assoc]

/-- **A crossing of the branch in the expansion and the wraps by the blocks of its string in the disc**: the map of the
subtree right of the identity of the string and left of the identity of the dual string (after arms without
variables), and the wraps by blocks spelling the string round the disc of the subtree, have the same right contexts. -/
theorem crossShape_ctxEq (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (s : Bool) {z1 z2 : CExpr P.R.signature}
    (hz1 : plusVarCount z1 = 0) (hz2 : plusVarCount z2 = 0) (Y Yd : ℕ × Bool) (rs : List (ℕ × Bool))
    (Δ : Disc Letter (Section14Composite.Piece P)) (e : CExpr P.R.signature)
    (hY : portWordAt 𝐖 Y = Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs))
    (hYd : portWordAt 𝐖 Yd = WordNode.dualWord (Cat.pws ws0 (blockPorts (Cat := Cat) ws0 rs)))
    (he : CtxEq X 𝐖 σ e (flatten Cat ws0 (Disc.term 𝐊 Δ))) :
    CtxEq X 𝐖 σ (.comp z1 (.comp (.tensor z2 (.identity Yd)) (.tensor (.identity Y) (.tensor e (.identity Yd)))))
      (flatten Cat ws0 (Disc.term 𝐊 (crossWraps Cat ws0 s rs Δ))) := by
  obtain ⟨hv, hc⟩ := crossWraps_prof (X := X) (σ := σ) hpws s rs Δ
  rw [ctxEq_iff_vprof] at he ⊢
  refine ⟨?_, ?_⟩
  · rw [hc, ← he.1]
    simp only [CExpr.ctgt, wordPerm_append, hY, hYd, mul_assoc]
  · rw [vprof_comp_left hz1, vprof_comp_left (by simp [plusVarCount, hz2]), vprof_tensor_left rfl,
      vprof_tensor_right rfl, hv, he.2]
    simp only [CExpr.ctgt, hYd]

/-! ## Listed readouts -/

theorem ctgt_readsAt {lg : ℕ → Letter → CExpr P.R.signature}
    (h : ∀ o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (lg o a) = [X.letterOf a]) :
    ∀ (off : ℕ) (w : Word), Cat.Listed w → CExpr.ctgt X 𝐖 (Cat.readsAt ws0 lg off w) = w.map X.letterOf
  | _, [], _ => by simp [PlusCatalogue.readsAt, CExpr.ctgt, word_emptyPort]
  | off, a :: w, hw => by
      simp only [PlusCatalogue.readsAt, CExpr.ctgt]
      rw [h off a (hw a List.mem_cons_self), ctgt_readsAt h (off + 1) w (fun b hb => hw b (List.mem_cons_of_mem _ hb))]
      rfl

variable {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i : ℕ}

theorem wordPerm_colourPort {s c : Bool} (hA : σ (X.letterOf (Cat.colourLetter s c)) = 1) :
    wordPerm σ (CExpr.ctgt X 𝐖 (.identity (Cat.colourPort ws0 s c))) = 1 := by
  simp [CExpr.ctgt, word_colourPort, wordPerm, hA]

/-- **A listed readout in the expansion and in the disc**: the same local tensor with its legs; in the disc the colour
of the side passes right of it. -/
theorem readout_ctxEq (hL : legT i = legD i) (hB : Backward ws0) (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hlegW : ∀ j o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (legD i j o a) = [X.letterOf a]) (s : Bool)
    (hA : σ (X.letterOf (Cat.colourLetter s false)) = 1) (k j : ℕ) :
    ∀ (d p : ℕ) (G : List ℕ) {e : CExpr P.R.signature} {Δ : Disc Letter (Section14Composite.Piece P)},
      Cat.readoutMap ws0 legT i s k d p j = some e → detRead Cat ws0 legD i s k d p j G = some Δ →
        CtxEq X 𝐖 σ e (flatten Cat ws0 (Disc.term 𝐊 Δ))
  | 0, p, G, e, Δ, he, hΔ => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hL,
        Option.map_eq_some_iff] at he
      obtain ⟨k', hk', rfl⟩ := he
      simp only [detRead, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hk', Option.map_some,
        Option.some.injEq] at hΔ
      subst hΔ
      rw [ctxEq_iff_vprof]
      refine ⟨?_, ?_⟩
      · simp only [readDisc0, Disc.term, Body.term, flatten, CExpr.ctgt, PlusCatalogue.wrapOcc]
        rw [ctgt_readsAt (fun o a ha => hlegW j o a ha) _ _ (hwl _), ctgt_idPorts_leafPorts (hwl _)]
        simp [Section14Composite.leafPorts, ctgt_idPorts_nil]
      · simp only [readDisc0, Disc.term, Body.term, flatten, readCapPiece, Section14Composite.readPiece]
        rw [vprof_comp_right (by simp [plusVarCount, pvc_idPorts]), vprof_comp_right (by simp [plusVarCount]),
          vprof_tensor_left rfl, vprof_comp_right (plusVarCount_crossLeft _ _ _ _ _), vprof_tensor_right rfl,
          wordPerm_colourPort hA, map_pshift_one]
  | d + 1, p, G, e, Δ, he, hΔ => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := he
      simp only [detRead, hxz, Option.bind_some, Option.map_eq_some_iff] at hΔ
      obtain ⟨Di, hDi, rfl⟩ := hΔ
      have ih := readout_ctxEq hL hB hpws hwl hlegW s hA k j d xz.2 _ hin hDi
      obtain ⟨-, hx, -⟩ := readoutSplit_lt hB hxz
      have hW := pws_refsCut (Cat := Cat) hB (xz.1 + 1) xz.1 true
        (wrapCuts (oflat Cat ws0 xz.1 true).length (oflat Cat ws0 xz.2 true).length G) hx
      exact crossShape_ctxEq hpws s rfl (plusVarCount_crossRight _ _ _ _ _) _ _ _ Di inner hW.symm
        (by rw [blockPorts, hW]; exact portWordAt_flip 𝐖 (Cat.flatAddr ws0 xz.1, true)) ih

/-! ## Subtrees -/

theorem pvc_crossTop (s : Bool) (Y : ℕ × Bool) :
    plusVarCount (.tensor (.identity (Cat.colourPort ws0 s false)) (.cup Y) : CExpr P.R.signature) = 0 := rfl

mutual
/-- **The map of a subtree in the expansion and the term of its disc have the same right contexts**, and the same
counter of local tensors after them. -/
theorem treeMap_ctxEq_detTree (hL : legT i = legD i) (hB : Backward ws0) (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps))
    (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hlegW : ∀ j o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (legD i j o a) = [X.letterOf a]) (s : Bool)
    (hA : σ (X.letterOf (Cat.colourLetter s false)) = 1) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) {e : CExpr P.R.signature} {j' : ℕ}
      {Δ : Disc Letter (Section14Composite.Piece P)} {j'' : ℕ},
      Cat.treeMap ws0 legT i s t j = some (e, j') → detTree Cat ws0 legD i s t j G = some (Δ, j'') →
        t.NodesBelow ws0.length → j' = j'' ∧ CtxEq X 𝐖 σ e (flatten Cat ws0 (Disc.term 𝐊 Δ))
  | .equality cs, j, G, e, j', Δ, j'', h, hD, hb => by
      rw [PlusCatalogue.treeMap] at h
      rw [detTree] at hD
      exact forestMap_ctxEq_detForest hL hB hpws hwl hlegW s hA cs j G h hD hb
  | .crossing _ p inv c, j, G, e, j', Δ, j'', h, hD, hb => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨⟨cj1, cj2⟩, hc, he⟩ := h
      rw [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨⟨dc1, dc2⟩, hdc, hΔ⟩ := hD
      simp only [Prod.mk.injEq] at he hΔ
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := hΔ
      obtain ⟨hp, hcb⟩ := hb
      obtain ⟨h1, h2⟩ := treeMap_ctxEq_detTree hL hB hpws hwl hlegW s hA c j _ hc hdc hcb
      refine ⟨h1, ?_⟩
      have hW := pws_refsCut (Cat := Cat) hB (p + 1) p (!inv)
        (wrapCuts (oflat Cat ws0 p (!inv)).length (dualItemsLen Cat ws0 c.items) G) hp
      cases inv
      · exact crossShape_ctxEq hpws s (pvc_crossTop s _) (plusVarCount_crossRight _ _ _ _ _) _ _ _ dc1 cj1 hW.symm
          (by rw [blockPorts, hW]; exact portWordAt_flip 𝐖 (Cat.flatAddr ws0 p, true)) h2
      · exact crossShape_ctxEq hpws s (pvc_crossTop s _) (plusVarCount_crossRight _ _ _ _ _) _ _ _ dc1 cj1 hW.symm
          (by rw [blockPorts, hW]; exact portWordAt_flip 𝐖 (Cat.flatAddr ws0 p, false)) h2
  | .readout _ k p d, j, G, e, j', Δ, j'', h, hD, _ => by
      rw [PlusCatalogue.treeMap, Option.map_eq_some_iff] at h
      obtain ⟨e₀, he₀, he⟩ := h
      rw [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨D₀, hD₀, hΔ⟩ := hD
      simp only [Prod.mk.injEq] at he hΔ
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := hΔ
      exact ⟨rfl, readout_ctxEq hL hB hpws hwl hlegW s hA k j d p G he₀ hD₀⟩
  | .corner _, j, G, e, j', Δ, j'', h, _, _ => by
      rw [PlusCatalogue.treeMap] at h
      cases h

/-- **The map of the further subtrees of an equality tensor and the term of their disc have the same right
contexts.** -/
theorem forestMap_ctxEq_detForest (hL : legT i = legD i) (hB : Backward ws0)
    (hpws : ∀ ps, Cat.Listed (Cat.pws ws0 ps)) (hwl : ∀ a, Cat.Listed (Cat.wl a))
    (hlegW : ∀ j o a, a ∈ Cat.letters → CExpr.ctgt X 𝐖 (legD i j o a) = [X.letterOf a]) (s : Bool)
    (hA : σ (X.letterOf (Cat.colourLetter s false)) = 1) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) {e : CExpr P.R.signature} {j' : ℕ}
      {Δ : Disc Letter (Section14Composite.Piece P)} {j'' : ℕ},
      Cat.forestMap ws0 legT i s cs j = some (e, j') → detForest Cat ws0 legD i s cs j G = some (Δ, j'') →
        cs.NodesBelow ws0.length → j' = j'' ∧ CtxEq X 𝐖 σ e (flatten Cat ws0 (Disc.term 𝐊 Δ))
  | .nil, j, G, e, j', Δ, j'', h, _, _ => by
      rw [PlusCatalogue.forestMap] at h
      cases h
  | .cons t .nil, j, G, e, j', Δ, j'', h, hD, hb => by
      rw [PlusCatalogue.forestMap] at h
      rw [detForest] at hD
      exact treeMap_ctxEq_detTree hL hB hpws hwl hlegW s hA t j G h hD hb.1
  | .cons t (.cons t' rest), j, G, e, j', Δ, j'', h, hD, hb => by
      rw [PlusCatalogue.forestMap] at h <;> try (intro hh; cases hh)
      rw [detForest] at hD <;> try (intro hh; cases hh)
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h hD
      obtain ⟨dup, hdup, ⟨tj1, tj2⟩, htj, ⟨rj1, rj2⟩, hrj, he⟩ := h
      obtain ⟨dup', hdup', ⟨dt1, dt2⟩, hdt, ⟨dr1, dr2⟩, hdr, hΔ⟩ := hD
      have hdd : dup' = dup := by
        unfold PlusCatalogue.occAt at hdup hdup'
        rw [hL] at hdup
        rw [hdup] at hdup'
        exact (Option.some.inj hdup').symm
      subst hdd
      obtain ⟨ht1, ht2⟩ := treeMap_ctxEq_detTree hL hB hpws hwl hlegW s hA t (j + 1) _ htj hdt hb.1
      subst ht1
      obtain ⟨hr1, hr2⟩ := forestMap_ctxEq_detForest hL hB hpws hwl hlegW s hA (.cons t' rest) tj2 G hrj hdr hb.2
      simp only [Prod.mk.injEq] at he hΔ
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := hΔ
      refine ⟨hr1, ?_⟩
      rw [ctxEq_iff_vprof] at ht2 hr2 ⊢
      have hI0 : CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 [])) = [] := ctgt_idPorts_nil
      have hIA : wordPerm σ (CExpr.ctgt X 𝐖 (Cat.idPorts ws0 (Section14Composite.leafPorts Cat ws0 [Cat.colourLetter s false]))) = 1 := by
        rw [ctgt_idPorts_leafPorts (by simp)]
        simp [wordPerm, hA]
      simp only [eqDisc, Disc.term, Body.term, flatten, dupCupPiece]
      refine ⟨?_, ?_⟩
      · simp only [CExpr.ctgt, wordPerm_append, hI0, ht2.1, hr2.1]
        simp [wordPerm]
      · rw [vprof_comp, vprof_comp, vprof_tensor_left (pvc_idPorts _), vprof_tensor_right (pvc_idPorts _), hIA,
          map_pshift_one, vprof_comp_right (by simp [plusVarCount]), vprof_tensor, vprof_tensor, vprof_tensor_right
          (pvc_idPorts _), ← ht2.2, ← hr2.2]
        simp only [CExpr.ctgt, hI0, List.append_nil, ← ht2.1]
        simp [wordPerm, map_pshift_one]
end

end Tree

end SymPlGH.Paper.Section14Record
