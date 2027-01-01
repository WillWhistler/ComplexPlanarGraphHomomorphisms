module

public import SymPlGH.Paper.Section14RecordZstarGateAligned
public import SymPlGH.Paper.Section14RecordZstarGateFixedLegs
public import SymPlGH.Paper.Section14RecordZstarGateOrientKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitReads

/-!
# The listed readouts against the decoders with orientations at the kit (Section 14.10; Lemma 14.37)

At the legs of the starts of the runs a target leg of a local tensor carrying a variable has a letter read forwards
(`target_forward_stdLegS_at`), so at the kit of the route a listed readout leaf faces the decoder of its label with
orientations (`kit_readoutLeaf_alignedO`): the decoder reads the letters of the readout wire, forward where the leg of
the readout carries a variable. The local tensors of the rest of a detached node face the decoders of its island core
with orientations (`kit_readsAlignedO_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **A target leg of a local tensor carrying a variable at the starts of the runs has a letter read forwards.** -/
theorem target_forward_stdLegS_at {i jj : ℕ} {u v : Word} (huv : Record.legWords Cat K r i jj = some (u, v)) (j : ℕ)
    (a : Letter) (ha : v[j]? = some a)
    (h : isReadLeg (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i jj (u.length + j) a) =
      true) : a.2 = false := by
  have hg : (u ++ v).getD (u.length + j) (0, false) = a := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show u.length + j - u.length = j by omega, ha]
    rfl
  unfold PlusCatalogue.stdLegS PlusCatalogue.stdLeg at h
  split_ifs at h with h1 h2
  · unfold Record.fwdOut at h1
    rw [huv] at h1
    simp only [fwdOutLeg, Bool.and_eq_true, decide_eq_true_eq, hg, Bool.not_eq_true'] at h1
    exact h1.2.2
  · unfold Record.runStarts Record.legLeaving at h2
    rw [huv] at h2
    simp only [show ¬ (u.length + j < u.length) by omega, ↓reduceIte, hg, Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2.1
  · simp [isReadLeg] at h

theorem chainFlags_readsAt_getD (ws : WordProgram) (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (off : ℕ) (w : Word) (o : ℕ), (chainFlags (Cat.readsAt ws lg off w)).getD o false = true →
      ∃ a, w[o]? = some a ∧ isReadLeg (lg (off + o) a) = true
  | _, [], o, h => by simp [PlusCatalogue.readsAt, chainFlags] at h
  | off, a :: w, o, h => by
      cases o with
      | zero => exact ⟨a, rfl, by simpa [PlusCatalogue.readsAt, chainFlags] using h⟩
      | succ o =>
          obtain ⟨b, hb, hr⟩ := chainFlags_readsAt_getD ws lg (off + 1) w o
            (by simpa [PlusCatalogue.readsAt, chainFlags] using h)
          exact ⟨b, by simpa using hb, by rwa [show off + (o + 1) = off + 1 + o by omega]⟩

end Generic

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

local notation "𝒞" => plusCatalogue X (routeBlocks X) (routeBanks X)


local notation "𝐁" => routeBlocks X
local notation "𝐕" => routeBanks X
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

/-- **A listed readout leaf faces the decoder of its label with orientations** at the kit of the route, at the legs of
the starts of the runs. -/
theorem kit_readoutLeaf_alignedO (K : RecordKit) (r : Record) {i : ℕ} {t : RTree} {w : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .detached t w) {m : Letter} (hm : (K.detached t r.program w).src = [m])
    {k p j : ℕ}
    (hmem : (j, [(𝒞).colourLetter ((𝒞).side m) false], (𝒞).wl ((𝒞).readoutWire ((𝒞).side m) k)) ∈
      (RTree.localWords (𝒞) ((𝒞).side m) t 2).1) (kk : ℕ)
    (F : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hF : (𝒞).readoutMap r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) i
      ((𝒞).side m) k 0 p j = some F)
    (I : IslandPorts (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hI : ∀ l, I.dec l = kitDec X (routeBlocks X) (routeBanks X) l) (Zw : Word) :
    ∃ e, islandBody I (.dec ((routeBlocks X).label ((𝒞).side m) k) Zw) kk = some e ∧
      ReadsAlignedO (kitForced X (routeBlocks X) (routeBanks X)) (plusOb (X := X) (B := 𝐁) (V := 𝐕)) (wrapUnits F)
        (decoderUnits e) := by
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r) with hlg
  have hw := legWords_of_mem_localWords (𝒞) K r hi hm hmem
  rw [PlusCatalogue.readoutMap] at hF
  unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at hF
  obtain ⟨kr, hkr, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp
    (kitDec_isSome X (routeBlocks X) (routeBanks X) ((𝒞).side m) k (by rw [hkr]; rfl))
  refine ⟨_, islandBody_dec I _ kk Zw ((hI _).trans hkd), ?_⟩
  erw [wrapUnits_wrapOcc_chain (𝒞) r.program (fun o a => legPiece_stdLegS (𝒞) r.program _ _ i j o a) kr,
    decoderUnits_decoderLeafC]
  have hwl : (𝒞).wl ((𝒞).readoutWire ((𝒞).side m) k) = 𝐁.wl (𝐁.block ((𝒞).side m) k) := by
    simp [plusCatalogue, flatLetter]
  refine .readout (kit_readout_not_forced X (routeBlocks X) (routeBanks X) _ k kr hkr) ?_ ?_ .nil
  · rw [length_chainFlags_readsAt, kitDec_output_of_readout X _ hkr hkd]
    simp [plusCatalogue, flatLetter]
  · intro o ho
    obtain ⟨a, ha, hrd⟩ := chainFlags_readsAt_getD (𝒞) r.program (lg i j) _ _ o ho
    have hf := target_forward_stdLegS_at (𝒞) K r hw o a ha hrd
    rw [kitDec_output_of_readout X _ hkr hkd]
    rw [hwl] at ha
    refine ⟨plusLo X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) a, ?_, ?_⟩
    · rw [List.map_append, List.dropLast_append_of_ne_nil (by simp)]
      simp [List.getElem?_map, ha]
    · rw [plusOb_lo]; exact hf

set_option maxHeartbeats 1600000 in
/-- **The local tensors of the rest of a detached node face the decoders of the core of its island with orientations**
at the kit of the route, at the starts of the runs. -/
theorem kit_readsAlignedO_detached (K : RecordKit)
    (r : Record) (hb : Backward r.program)
    (env : ℕ → Option (CExpr (plusDataKit X 𝐁 𝐕).R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
    (incl rest r₁ tcl core : CExpr (plusDataKit X 𝐁 𝐕).R.signature)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝒞).NodeCovered r.program K (.detached t w))
    (hnode : (𝒞).nodePlus r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) K (r.exprLegs K)
      env i (.detached t w) = some (.comp incl rest))
    (heval : evalIsland (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r)) r i t w =
      some (.tensor (.identity ((𝒞).emptyAddr r.program, false)) (.comp r₁ (.comp tcl core)))) :
    ReadsAlignedO (kitForced X 𝐁 𝐕) (plusOb (X := X) (B := 𝐁) (V := 𝐕)) (wrapUnits rest) (decoderUnits core) := by
  have hS : StartsAux (𝒞) K r (Record.runStarts (𝒞) K r) := startsAux_runStarts (𝒞) K r
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) (Record.runStarts (𝒞) K r) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝒞) r.program _ _ i j o a
  obtain ⟨m, hm, -, -, -, htree⟩ := hcov
  obtain ⟨one, two, tm, j', l, hone, htm, htwo, -, rfl⟩ := nodePlus_detached_rest (𝒞) r.program lg K _ env hnode hm
  have hdet : evalDetached (𝒞) 𝐄 K r.program t w = some ((𝒞).side m, m.1, (𝒞).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  obtain ⟨body, hbody, rfl⟩ := evalIsland_core (𝒞) 𝐄 K lg r heval hdet
  -- the tree
  have hwire : ∀ k, (𝒞).wl ((𝒞).readoutWire ((𝒞).side m) k) ≠
      [(𝒞).colourLetter ((𝒞).side m) false, (𝒞).colourLetter ((𝒞).side m) false] := by
    intro k hk
    have hmem : (𝒞).colourLetter ((𝒞).side m) false ∈ (𝒞).wl ((𝒞).readoutWire ((𝒞).side m) k) := by
      rw [hk]; exact List.mem_cons_self
    have hold := flatLetter_old X 𝐁 ((𝒞).readoutWire ((𝒞).side m) k) _ hmem
    exact (routeStrand_names X (routeTyping X) ((𝒞).side m)).2 hold
  have hdupF : ∀ u ∈ wrapUnits ((((𝒞).eqDup ((𝒞).side m)).map fun k => (𝒞).wrapOcc r.program ((𝒞).idLegs r.program) k
      [(𝒞).colourLetter ((𝒞).side m) false] [(𝒞).colourLetter ((𝒞).side m) false,
        (𝒞).colourLetter ((𝒞).side m) false]).getD (.cup (0, false))), kitForced X 𝐁 𝐕 u.1 = true := by
    cases hd : (𝒞).eqDup ((𝒞).side m) with
    | none => intro u hu; simp [wrapUnits] at hu
    | some kd =>
        intro u hu
        simp only [Option.map_some, Option.getD_some] at hu
        rw [wrapUnits_wrapOcc_chain (𝒞) r.program (fun o a => rfl) kd] at hu
        rw [List.mem_singleton.mp hu]
        exact kitForced_eqDup X 𝐁 𝐕 _ hd
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝒞) 𝐄 K r.program ((𝒞).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝒞).colourLetter ((𝒞).side m) false) (𝐄.decZ ((𝒞).side m))
      ((𝒞).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝒞) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝒞).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝒞) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝒞) r.program a
      · rw [he]; exact (𝒞).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝒞) 𝐄 K r hlt hi hdet good ((𝒞).emptyAddr r.program, false)
    (𝐄.labCl ((𝒞).side m) m.1) (𝐄.labCu ((𝒞).side m)) (𝐄.labDp ((𝒞).side m)) (𝐄.labSl ((𝒞).side m))
    (𝐄.labDl ((𝒞).side m)) (𝐄.decs ((𝒞).side m))
  obtain ⟨e, he, hal⟩ := readsAlignedO_treeMap (𝒞) r.program lg i ((𝒞).side m) _ _ _ _ _ _ _ _ (plusOb (X := X) (B := 𝐁) (V := 𝐕)) hb
    (RTree.localWords (𝒞) ((𝒞).side m) t 2).1 _
    (fun j c hj hc => occAt_eqDup_detached (𝒞) K r hS hi hm hwire hj c hc) hdupF
    (fun k p j kk F hmem hF _ _ => kit_readoutLeaf_alignedO X K r hi hm hmem kk F hF _ (fun l => rfl) _) t 2 0 tm j' htm (fun x hx => hx) htree hpl
  obtain rfl : e = body := Option.some.inj (he.symm.trans hbody)
  -- the units of the rest
  obtain ⟨f, g, rfl, hf⟩ := treeMap_head (𝒞) r.program lg i ((𝒞).side m) t 2 tm j' htm
  unfold PlusCatalogue.occAt at hone htwo
  obtain ⟨kone, hkone, rfl⟩ := Option.map_eq_some_iff.mp hone
  obtain ⟨ktwo, hktwo, rfl⟩ := Option.map_eq_some_iff.mp htwo
  have h1 : wrapUnits (CExpr.comp ((𝒞).wrapOcc r.program (lg i 1) kone [] [(𝒞).colourLetter ((𝒞).side m) false])
      (CExpr.comp f g)) = wrapUnits ((𝒞).wrapOcc r.program (lg i 1) kone [] [(𝒞).colourLetter ((𝒞).side m) false]) ++
      wrapUnits (CExpr.comp f g) := by
    cases f with
    | occ k => exact absurd rfl (hf k)
    | _ => rfl
  have hd : decoderUnits (CExpr.comp (.table (𝐄.labCu ((𝒞).side m)) (islandPortsAt (𝐄.leafP r.program)
      ((𝒞).colourLetter ((𝒞).side m) false) (𝐄.decZ ((𝒞).side m)) (evalBase (𝒞) 𝐄 K r i) ((𝒞).detachedP r.program t)
      ((𝒞).emptyAddr r.program, false) (𝐄.labCl ((𝒞).side m) m.1) (𝐄.labCu ((𝒞).side m)) (𝐄.labDp ((𝒞).side m))
      (𝐄.labSl ((𝒞).side m)) (𝐄.labDl ((𝒞).side m)) (𝐄.decs ((𝒞).side m))).root
      (islandPortsAt (𝐄.leafP r.program)
      ((𝒞).colourLetter ((𝒞).side m) false) (𝐄.decZ ((𝒞).side m)) (evalBase (𝒞) 𝐄 K r i) ((𝒞).detachedP r.program t)
      ((𝒞).emptyAddr r.program, false) (𝐄.labCl ((𝒞).side m) m.1) (𝐄.labCu ((𝒞).side m)) (𝐄.labDp ((𝒞).side m))
      (𝐄.labSl ((𝒞).side m)) (𝐄.labDl ((𝒞).side m)) (𝐄.decs ((𝒞).side m))).leg) e) = decoderUnits e := by
    simp [decoderUnits]
  erw [hd]
  have hw : wrapUnits (CExpr.comp (.tensor (.identity ((𝒞).colourPort r.program ((𝒞).side m) true))
      (.tensor (CExpr.comp ((𝒞).wrapOcc r.program (lg i 1) kone [] [(𝒞).colourLetter ((𝒞).side m) false])
        (CExpr.comp f g)) (.identity ((𝒞).colourPort r.program ((𝒞).side m) false))))
      (.comp (.tensor (.identity ((𝒞).colourPort r.program ((𝒞).side m) true))
          ((𝒞).crossLeft r.program ((𝒞).side m) false ((𝒞).ports r.program (dualItems l))))
        (.tensor ((𝒞).wrapOcc r.program (lg i j') ktwo
          [(𝒞).colourLetter ((𝒞).side m) true, (𝒞).colourLetter ((𝒞).side m) false] [])
          ((𝒞).idPorts r.program ((𝒞).ports r.program (dualItems l)))))) =
      wrapUnits ((𝒞).wrapOcc r.program (lg i 1) kone [] [(𝒞).colourLetter ((𝒞).side m) false]) ++
        (wrapUnits (CExpr.comp f g) ++ wrapUnits ((𝒞).wrapOcc r.program (lg i j') ktwo
          [(𝒞).colourLetter ((𝒞).side m) true, (𝒞).colourLetter ((𝒞).side m) false] [])) := by
    show [] ++ (wrapUnits (CExpr.comp _ (CExpr.comp f g)) ++ []) ++
      (([] ++ wrapUnits ((𝒞).crossLeft r.program ((𝒞).side m) false _)) ++
        (wrapUnits ((𝒞).wrapOcc r.program (lg i j') ktwo _ []) ++ wrapUnits ((𝒞).idPorts r.program _))) = _
    rw [h1, wrapUnits_of_cexprNoVars _ (cexprNoVars_crossLeft (𝒞) r.program _ _ _),
      wrapUnits_of_cexprNoVars _ (cexprNoVars_idPorts (𝒞) r.program _)]
    simp
  erw [hw, wrapUnits_wrapOcc_chain (𝒞) r.program (hpiece i 1) kone,
    wrapUnits_wrapOcc_chain (𝒞) r.program (hpiece i j') ktwo]
  refine .forced (kitForced_eqOne X 𝐁 𝐕 _ hkone) ?_
  rw [show ∀ x : List (WrapUnit (plusDataKit X 𝐁 𝐕).R.signature), ([] : List _).append x = x from fun _ => rfl,
    ← List.append_nil (decoderUnits e)]
  exact ReadsAlignedO.append hal (.forced (kitForced_eqTwo X 𝐁 𝐕 _ hktwo) .nil)

end Kit

end SymPlGH.Paper.Section14Record
