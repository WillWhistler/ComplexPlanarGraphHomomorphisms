module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksCrossLeft

/-!
# The target of the map of a tree and the two sides of the colour crossing, read by ports (Lemma 14.40, (R3))

The target of the map of a detached tree is read by its ports (`mapTreePorts`), tied to the occurrences
(`sideTied_treeMap`). The source of the crossing of a colour letter with a list of ports from its right is read by the
ports and the colour, its target by the colour and the ports (`sideTied_crossLeft_src`, `sideTied_crossLeft_tgt`), and
its joins carry the occurrences (`goodE_crossLeft`). (Lemma 14.22.)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- A list of letters of a part read by ports, as letters of the whole. -/
theorem SideTied.lift {c d : CExpr P.R.signature} {o o' Q : ℕ} {T : List (ℕ × ℕ)} {W : List (ℕ × Bool)}
    (h : SideTied Cat ws d o' Q T W)
    (hback : ∀ B p, OccAtO Cat ws c o Q B → p < Cat.qLen ws Q → blockLetter (Cat.plusProgram ws) Q B p ∈ T →
      OccAtO Cat ws d o' Q B)
    (hfwd : ∀ B, OccAtO Cat ws d o' Q B → OccAtO Cat ws c o Q B) : SideTied Cat ws c o Q T W := by
  refine ⟨fun B p k hB hp hk => h.1 B p k (hback B p hB hp (List.mem_of_getElem? hk)) hp hk,
    fun L w R kd hW hk => ?_⟩
  obtain ⟨B, hB, hx⟩ := h.2 L w R kd hW hk
  exact ⟨B, hfwd B hB, hx⟩

theorem SideTied.comp_right' {f g : CExpr P.R.signature} {o Q : ℕ} {T : List (ℕ × ℕ)} {W : List (ℕ × Bool)}
    (h : SideTied Cat ws g (o + leafCount f) Q T W) (hT : ∀ x ∈ T, o + leafCount f ≤ x.1) :
    SideTied Cat ws (.comp f g) o Q T W :=
  h.lift (fun B p hB _ hm => by
    rcases hB.of_comp with h0 | h0
    · have := (occ_leaf_range h0).2; have := hT _ hm; rw [tangleBlockLetter_fst] at this; omega
    · exact h0) (fun _ h => h.comp_right)

theorem SideTied.comp_left' {f g : CExpr P.R.signature} {o Q : ℕ} {T : List (ℕ × ℕ)} {W : List (ℕ × Bool)}
    (h : SideTied Cat ws f o Q T W) (hT : ∀ x ∈ T, x.1 < o + leafCount f) :
    SideTied Cat ws (.comp f g) o Q T W :=
  h.lift (fun B p hB _ hm => by
    rcases hB.of_comp with h0 | h0
    · exact h0
    · have := (occ_leaf_range h0).1; have := hT _ hm; rw [tangleBlockLetter_fst] at this; omega)
    (fun _ h => h.comp_left)

theorem sideTied_tensor_tgt {f g : CExpr P.R.signature} {o Q : ℕ} {W₁ W₂ : List (ℕ × Bool)}
    (hf : SideTied Cat ws f o Q (tgtL (Cat.plusProgram ws) f o) W₁)
    (hg : SideTied Cat ws g (o + leafCount f) Q (tgtL (Cat.plusProgram ws) g (o + leafCount f)) W₂)
    (hl : (tgtL (Cat.plusProgram ws) f o).length = Cat.pLen ws W₁) :
    SideTied Cat ws (.tensor f g) o Q (tgtL (Cat.plusProgram ws) (.tensor f g) o) (W₁ ++ W₂) := by
  rw [tgtL_tensor]
  refine SideTied.append (hf.lift (fun B p hB _ hm => ?_) (fun _ h => h.tensor_left))
    (hg.lift (fun B p hB _ hm => ?_) (fun _ h => h.tensor_right)) hl
  · rcases hB.of_tensor with h0 | h0
    · exact h0
    · have := (occ_leaf_range h0).1; have := (tgtL_lt Cat ws f hm).2; rw [tangleBlockLetter_fst] at this; omega
  · rcases hB.of_tensor with h0 | h0
    · have := (occ_leaf_range h0).2; have := (tgtL_lt Cat ws g hm).1; rw [tangleBlockLetter_fst] at this; omega
    · exact h0

theorem sideTied_tensor_src {f g : CExpr P.R.signature} {o Q : ℕ} {W₁ W₂ : List (ℕ × Bool)}
    (hf : SideTied Cat ws f o Q (srcLs (Cat.plusProgram ws) f o) W₁)
    (hg : SideTied Cat ws g (o + leafCount f) Q (srcLs (Cat.plusProgram ws) g (o + leafCount f)) W₂)
    (hl : (srcLs (Cat.plusProgram ws) f o).length = Cat.pLen ws W₁) :
    SideTied Cat ws (.tensor f g) o Q (srcLs (Cat.plusProgram ws) (.tensor f g) o) (W₁ ++ W₂) := by
  rw [srcLs_tensor]
  refine SideTied.append (hf.lift (fun B p hB _ hm => ?_) (fun _ h => h.tensor_left))
    (hg.lift (fun B p hB _ hm => ?_) (fun _ h => h.tensor_right)) hl
  · rcases hB.of_tensor with h0 | h0
    · exact h0
    · have := (occ_leaf_range h0).1; have := (srcLs_lt Cat ws f hm).2; rw [tangleBlockLetter_fst] at this; omega
  · rcases hB.of_tensor with h0 | h0
    · have := (occ_leaf_range h0).2; have := (srcLs_lt Cat ws g hm).1; rw [tangleBlockLetter_fst] at this; omega
    · exact h0

theorem sideTied_comp_tgt {f g : CExpr P.R.signature} {o Q : ℕ} {W : List (ℕ × Bool)}
    (h : SideTied Cat ws g (o + leafCount f) Q (tgtL (Cat.plusProgram ws) g (o + leafCount f)) W) :
    SideTied Cat ws (.comp f g) o Q (tgtL (Cat.plusProgram ws) (.comp f g) o) W :=
  h.comp_right' fun _ hx => (tgtL_lt Cat ws g hx).1

theorem sideTied_comp_src {f g : CExpr P.R.signature} {o Q : ℕ} {W : List (ℕ × Bool)}
    (h : SideTied Cat ws f o Q (srcLs (Cat.plusProgram ws) f o) W) :
    SideTied Cat ws (.comp f g) o Q (srcLs (Cat.plusProgram ws) (.comp f g) o) W :=
  h.comp_left' fun _ hx => (srcLs_lt Cat ws f hx).2

theorem sideTied_identity_tgt (w : ℕ × Bool) (o Q : ℕ) :
    SideTied Cat ws (CExpr.identity (S := P.R.signature) w) o Q
      (tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o) [w] := by
  have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (c := .identity w) (o := o) (Q := Q) [(o, w, false)]
    (fun R hR => by
      simp only [List.mem_singleton] at hR; subst hR
      exact ⟨.identity w, by simp [leavesFrom], rfl⟩)
  have e : Cat.runsLetters ws [(o, w, false)] = tgtL (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o := by
    rw [tgtL_identity']; simp [PlusCatalogue.runsLetters, PlusCatalogue.runLetters]
  rw [e] at h; exact h

theorem sideTied_identity_src (w : ℕ × Bool) (o Q : ℕ) :
    SideTied Cat ws (CExpr.identity (S := P.R.signature) w) o Q
      (srcLs (Cat.plusProgram ws) (CExpr.identity (S := P.R.signature) w) o) [w] := by
  have h := sideTied_identity_tgt (Cat := Cat) (ws := ws) w o Q
  rwa [tgtL_identity', ← srcLs_identity'] at h

theorem sideTied_idPorts_tgt (W : List (ℕ × Bool)) (o Q : ℕ) :
    SideTied Cat ws (Cat.idPorts ws W) o Q (tgtL (Cat.plusProgram ws) (Cat.idPorts ws W) o) W := by
  have h := sideTied_runLeafs (Cat := Cat) (ws := ws) (Q := Q) (idRuns W o) (fun R hR => runLeaf_idRuns Cat ws W o hR)
  rw [idRuns_ports, ← tgtL_idPorts_runs] at h; exact h

theorem sideTied_idPorts_src (W : List (ℕ × Bool)) (o Q : ℕ) :
    SideTied Cat ws (Cat.idPorts ws W) o Q (srcLs (Cat.plusProgram ws) (Cat.idPorts ws W) o) W := by
  rw [srcLs_idPorts]; exact sideTied_idPorts_tgt W o Q

theorem goodE_idPorts' : ∀ (W : List (ℕ × Bool)) (o Q : ℕ), GoodE Cat ws (Cat.idPorts ws W) o Q
  | [], _, _ => goodE_identity _ _ _
  | [_], _, _ => goodE_identity _ _ _
  | _ :: _ :: W, o, Q => (goodE_identity _ o Q).tensor (goodE_idPorts' (_ :: W) _ Q)

variable {Q : ℕ} (hQ : Q < Cat.n0 ws)
include hQ

/-! ## The target of the map of a tree -/

omit hQ in
theorem sideTied_crossShapeE {cp Y Yd : ℕ × Bool} {CR inner : CExpr P.R.signature} {Wi : List (ℕ × Bool)} {o : ℕ}
    (hi : ∀ o', SideTied Cat ws inner o' Q (tgtL (Cat.plusProgram ws) inner o') Wi)
    (hl : (tgtL (Cat.plusProgram ws) inner 0).length = Cat.pLen ws Wi) :
    SideTied Cat ws (crossShapeE cp Y Yd CR inner) o Q
      (tgtL (Cat.plusProgram ws) (crossShapeE cp Y Yd CR inner) o) (Y :: (Wi ++ [Yd])) := by
  unfold crossShapeE
  refine sideTied_comp_tgt (sideTied_comp_tgt ?_)
  have e : Y :: (Wi ++ [Yd]) = [Y] ++ (Wi ++ [Yd]) := rfl
  rw [e]
  refine sideTied_tensor_tgt (sideTied_identity_tgt Y _ Q) (sideTied_tensor_tgt (hi _)
    (sideTied_identity_tgt Yd _ Q) (by rw [length_tgtL_zero_offset]; exact hl)) ?_
  rw [length_tgtL_zero_offset]; exact length_tgtL_identity'' Y

theorem sideTied_readoutMap (i : ℕ) (s : Bool) (k : ℕ) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (d p j : ℕ) (e : CExpr P.R.signature), Cat.readoutMap ws (Cat.legTag ws) i s k d p j = some e →
      MapReadoutOK Cat ws s k d p → ∀ o, SideTied Cat ws e o Q (tgtL (Cat.plusProgram ws) e o) (readoutPorts Cat ws s k d p)
  | 0, p, j, e, he, hok, o => by
    obtain ⟨-, hsome⟩ := hok
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hsome
    simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt, PlusCatalogue.occAt, hkk, Option.map_some,
      Option.some.injEq] at he
    subst he
    have hu : ∀ a ∈ [Cat.colourLetter s false], a ∈ Cat.letters := by simp [Cat.colourLetter_mem s false]
    have hv : ∀ a ∈ Cat.wl (Cat.readoutWire s k), a ∈ Cat.letters := Cat.wl_listed _
    refine sideTied_dead (fun w hw => ?_) (fun x _ B p hB _ _ => wrapOcc_dead hQ i j kk _ _ hu hv o B hB)
    simp only [readoutPorts, List.mem_map] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    exact portOccs_leaf_plus (hv a ha) hQ false
  | d + 1, p, j, e, he, hok, o => by
    obtain ⟨x, z, hxz, hx, hok'⟩ := hok
    have hok'' : MapReadoutOK Cat ws s k d z := hok'
    simp only [PlusCatalogue.readoutMap, hxz, Option.bind_some, Option.map_eq_some_iff] at he
    obtain ⟨inner, hinner, rfl⟩ := he
    have ih := sideTied_readoutMap i s k hcol d z j inner hinner hok''
    have hl : (tgtL (Cat.plusProgram ws) inner 0).length = Cat.pLen ws (readoutPorts Cat ws s k d z) := by
      obtain ⟨π, -, -, hlen, -⟩ := tangle_readoutMap i s k hcol d z j inner hinner hok'' 0
      rw [length_tgtL, hlen, pLen_readoutPorts s k d z hok'']
    simp only [readoutPorts, hxz]
    exact sideTied_crossShapeE ih hl

mutual
/-- **The target of the map of a tree is read by its ports, tied to the occurrences.** -/
theorem sideTied_treeMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (t : RTree) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws (Cat.legTag ws) i s t j = some (e, j') → TreeOK Cat ws s t → ∀ o,
        SideTied Cat ws e o Q (tgtL (Cat.plusProgram ws) e o) (mapTreePorts Cat ws s t)
  | .equality cs, j, e, j', h, hok, o => sideTied_forestMap i s hcol cs j e j' h hok o
  | .crossing _ p inv c, j, e, j', h, hok, o => by
    obtain ⟨hp, hok'⟩ := hok
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨cj, hcj, he, -⟩ := h
    subst he
    have ih := sideTied_treeMap i s hcol c j cj.1 cj.2 hcj hok'
    have hl : (tgtL (Cat.plusProgram ws) cj.1 0).length = Cat.pLen ws (mapTreePorts Cat ws s c) := by
      obtain ⟨π, -, -, hlen, -⟩ := mapSpec_treeMap i s hcol c j cj.1 cj.2 hcj hok' 0
      rw [length_tgtL, hlen, pLen_mapTreePorts s c hok']
    simp only [mapTreePorts]
    exact sideTied_crossShapeE ih hl
  | .readout _ k p d, j, e, j', h, hok, o => by
    simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e0, he0, he, -⟩ := h
    subst he
    exact sideTied_readoutMap hQ i s k hcol d p j e0 he0 hok o
  | .corner _, j, e, j', h, _, _ => by simp [PlusCatalogue.treeMap] at h

theorem sideTied_forestMap (i : ℕ) (s : Bool) (hcol : ∀ c, Cat.colourLetter s c ∈ Cat.letters) :
    ∀ (cs : RForest) (j : ℕ) (e : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws (Cat.legTag ws) i s cs j = some (e, j') → ForestOK Cat ws s cs → ∀ o,
        SideTied Cat ws e o Q (tgtL (Cat.plusProgram ws) e o) (mapForestPorts Cat ws s cs)
  | .nil, j, e, j', h, _, _ => by simp [PlusCatalogue.forestMap] at h
  | .cons t .nil, j, e, j', h, hok, o => sideTied_treeMap i s hcol t j e j' h hok.1 o
  | .cons t (.cons t' r'), j, e, j', h, hok, o => by
    simp only [PlusCatalogue.forestMap, PlusCatalogue.occAt, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨dup, ⟨kd, hkd, rfl⟩, tj, htj, rj, hrj, he, -⟩ := h
    subst he
    have hR := sideTied_forestMap i s hcol (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2
    have hT := sideTied_treeMap i s hcol t (j + 1) tj.1 tj.2 htj hok.1
    have hl : (tgtL (Cat.plusProgram ws) rj.1 0).length = Cat.pLen ws (mapForestPorts Cat ws s (.cons t' r')) := by
      obtain ⟨π, -, -, hlen, -⟩ := mapSpec_forestMap i s hcol (.cons t' r') tj.2 rj.1 rj.2 hrj hok.2 0
      rw [length_tgtL, hlen, pLen_mapForestPorts s (.cons t' r') hok.2]
    simp only [mapForestPorts]
    exact sideTied_comp_tgt (sideTied_tensor_tgt (hR _) (hT _) (by rw [length_tgtL_zero_offset]; exact hl))
end

/-! ## The colour crossing -/

theorem sideTied_crossP_src {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) (o : ℕ) :
    SideTied Cat ws (Cat.crossProgram ws sc cc w) o Q (srcLs (Cat.plusProgram ws) (Cat.crossProgram ws sc cc w) o)
      [w, Cat.colourPort ws sc cc] := by
  obtain ⟨hs, ht, hls, -⟩ := crossP_occs hw hQ sc cc
  have hcol := Cat.colourLetter_mem sc cc
  have hm : (o, Cat.crossProgram ws sc cc w) ∈ leavesFrom (Cat.crossProgram ws sc cc w) o := by
    simp [PlusCatalogue.crossProgram, leavesFrom]
  have e : srcLs (Cat.plusProgram ws) (Cat.crossProgram ws sc cc w) o = lts o (Cat.plen ws w) ++ [(o, Cat.plen ws w)] := by
    simp only [PlusCatalogue.crossProgram, srcLs, runSrc, lettersAt, List.map_map]
    rw [hls, ← lts_succ']
    simp [lts]
  rw [e, show [w, Cat.colourPort ws sc cc] = [w] ++ [Cat.colourPort ws sc cc] from rfl]
  refine SideTied.append (sideTied_segTie (segTie_table_src hm hs ht hls)) (sideTied_dead ?_ ?_) (length_lts _ _)
  · simp only [List.mem_singleton]; rintro w' rfl; exact portOccs_leaf_plus hcol hQ false
  · simp only [List.mem_singleton]; rintro x rfl; exact (table_blockless hm hs ht hls).1

theorem sideTied_crossP_tgt {w : ℕ × Bool} (hw : w.1 < Cat.n1 ws) (sc cc : Bool) (o : ℕ) :
    SideTied Cat ws (Cat.crossProgram ws sc cc w) o Q (tgtL (Cat.plusProgram ws) (Cat.crossProgram ws sc cc w) o)
      [Cat.colourPort ws sc cc, w] := by
  obtain ⟨hs, ht, hls, -⟩ := crossP_occs hw hQ sc cc
  have hcol := Cat.colourLetter_mem sc cc
  have hm : (o, Cat.crossProgram ws sc cc w) ∈ leavesFrom (Cat.crossProgram ws sc cc w) o := by
    simp [PlusCatalogue.crossProgram, leavesFrom]
  have hl2 : (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc false, false)).length =
      Cat.plen ws w + 1 := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, Cat.word_catAddr ws w.1 hw, List.length_cons,
      PlusCatalogue.plen]
    rw [PlusCatalogue.word_portNode Cat ws w.1 hw w.2]
    rfl
  have e : tgtL (Cat.plusProgram ws) (Cat.crossProgram ws sc cc w) o =
      [(o, (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)).length)] ++
        (List.range (Cat.plen ws w)).map fun i =>
          (o, (portWordAt (Cat.plusProgram ws) (Cat.catAddr ws w.1 w.2 sc cc true, false)).length + 1 + i) := by
    simp only [PlusCatalogue.crossProgram, tgtL, runTgt, List.map_map, hl2]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]
    intro i _; omega
  rw [e, show [Cat.colourPort ws sc cc, w] = [Cat.colourPort ws sc cc] ++ [w] from rfl]
  refine SideTied.append (sideTied_dead ?_ ?_) (sideTied_segTie (segTie_table_tgt hm hs ht hls))
    (by
      have := colourPort_length (ws := ws) hcol
      simp only [PlusCatalogue.pLen, PlusCatalogue.plen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_singleton]
      omega)
  · simp only [List.mem_singleton]; rintro w' rfl; exact portOccs_leaf_plus hcol hQ false
  · simp only [List.mem_singleton]; rintro x rfl; exact (table_blockless hm hs ht hls).2

theorem sideTied_crossLeftRev (sc cc : Bool) (hcol : Cat.colourLetter sc cc ∈ Cat.letters) :
    ∀ (l : List (ℕ × Bool)), (∀ q ∈ l, q.1 < Cat.n1 ws) → ∀ o,
      SideTied Cat ws (Cat.crossLeftRev ws sc cc l) o Q (srcLs (Cat.plusProgram ws) (Cat.crossLeftRev ws sc cc l) o)
        (l.reverse ++ [Cat.colourPort ws sc cc]) ∧
      SideTied Cat ws (Cat.crossLeftRev ws sc cc l) o Q (tgtL (Cat.plusProgram ws) (Cat.crossLeftRev ws sc cc l) o)
        (Cat.colourPort ws sc cc :: l.reverse) ∧
      GoodE Cat ws (Cat.crossLeftRev ws sc cc l) o Q
  | [], _, o => ⟨sideTied_identity_src _ o Q, sideTied_identity_tgt _ o Q, goodE_identity _ o Q⟩
  | q :: rest, hl, o => by
    have hr : ∀ x ∈ rest, x.1 < Cat.n1 ws := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hq : q.1 < Cat.n1 ws := hl q List.mem_cons_self
    have hlen := lengths_crossLeftRev (ws := ws) sc cc hcol rest hr
    have hcp : Cat.plen ws (Cat.colourPort ws sc cc) = 1 := colourPort_length hcol
    set f : CExpr P.R.signature := .tensor (Cat.idPorts ws rest.reverse) (Cat.crossLeft1 ws sc cc q)
    set g : CExpr P.R.signature := .tensor (Cat.crossLeftRev ws sc cc rest) (.identity q)
    have hfS : SideTied Cat ws f o Q (srcLs (Cat.plusProgram ws) f o) (rest.reverse ++ [q, Cat.colourPort ws sc cc]) :=
      sideTied_tensor_src (sideTied_idPorts_src _ o Q) (sideTied_crossP_src hQ hq sc cc _)
        (by rw [srcLs_idPorts, length_tgtL_idPorts'])
    have hfT : SideTied Cat ws f o Q (tgtL (Cat.plusProgram ws) f o) (rest.reverse ++ [Cat.colourPort ws sc cc, q]) :=
      sideTied_tensor_tgt (sideTied_idPorts_tgt _ o Q) (sideTied_crossP_tgt hQ hq sc cc _)
        (length_tgtL_idPorts' Cat ws _ o)
    obtain ⟨ihS, ihT, ihG⟩ := sideTied_crossLeftRev sc cc hcol rest hr (o + leafCount f)
    have hgS : SideTied Cat ws g (o + leafCount f) Q (srcLs (Cat.plusProgram ws) g (o + leafCount f))
        ((rest.reverse ++ [Cat.colourPort ws sc cc]) ++ [q]) :=
      sideTied_tensor_src ihS (sideTied_identity_src q _ Q) (by rw [length_srcLs_zero_offset]; exact hlen.2)
    have hgT : SideTied Cat ws g (o + leafCount f) Q (tgtL (Cat.plusProgram ws) g (o + leafCount f))
        ((Cat.colourPort ws sc cc :: rest.reverse) ++ [q]) :=
      sideTied_tensor_tgt ihT (sideTied_identity_tgt q _ Q) (by rw [length_tgtL_zero_offset]; exact hlen.1)
    have e₁ : (rest.reverse ++ [Cat.colourPort ws sc cc]) ++ [q] = rest.reverse ++ [Cat.colourPort ws sc cc, q] := by
      simp
    rw [e₁] at hgS
    have hfG : GoodE Cat ws f o Q := (goodE_idPorts' _ o Q).tensor (goodE_crossP hQ hq sc cc _)
    have hgG : GoodE Cat ws g (o + leafCount f) Q := ihG.tensor (goodE_identity _ _ Q)
    have hc : ([] ++ tgtL (Cat.plusProgram ws) f o ++ [], [] ++ srcLs (Cat.plusProgram ws) g (o + leafCount f) ++ []) ∈
        compPairs (Cat.plusProgram ws) (.comp f g) o := by
      simp only [List.nil_append, List.append_nil, compPairs, tgtL, srcLs]; exact List.mem_cons_self
    refine ⟨sideTied_comp_src ?_, sideTied_comp_tgt ?_, GoodE.comp hfG hgG
      (ifaceOn_tied hc rfl (hfT.comp_left' fun x hx => (tgtL_lt Cat ws f hx).2)
        (hgS.comp_right' fun x hx => (srcLs_lt Cat ws g hx).1) (PortMap.refl Q _) (PortMap.refl Q _))⟩
    · have e : (q :: rest).reverse ++ [Cat.colourPort ws sc cc] = rest.reverse ++ [q, Cat.colourPort ws sc cc] := by
        simp
      rw [e]; exact hfS
    · have e : Cat.colourPort ws sc cc :: (q :: rest).reverse = (Cat.colourPort ws sc cc :: rest.reverse) ++ [q] := by
        simp
      rw [e]; exact hgT

end SymPlGH.Paper.Section14Record
