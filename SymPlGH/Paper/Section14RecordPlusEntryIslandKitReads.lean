module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitAlign
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitDec
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeafHalf
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitShape
public import SymPlGH.Paper.Section14RecordPlusEntryDetachedKit
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLegs

/-!
# A listed readout leaf against its decoder at the kit (Section 14.10)

A local tensor with leg pieces on all its legs is one unit (`wrapUnits_wrapOcc_chain`), whose target flags are as many as
its target letters. At the kit of the route a listed readout leaf, unforced, faces the decoder of its label, whose reads
are as many as the letters of its readout wire (`kit_readoutLeaf_aligned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem length_chainFlags_readsAt (lg : ℕ → Letter → CExpr P.R.signature) :
    ∀ (off : ℕ) (w : Word), (chainFlags (Cat.readsAt ws lg off w)).length = w.length
  | _, [] => rfl
  | off, a :: w => by
      simp only [PlusCatalogue.readsAt, chainFlags, List.length_cons, length_chainFlags_readsAt lg (off + 1) w]

/-- **A local tensor with leg pieces on its legs is one unit.** -/
theorem wrapUnits_wrapOcc_chain {lg : ℕ → Letter → CExpr P.R.signature} (hl : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (u v : Word) :
    wrapUnits (Cat.wrapOcc ws lg k u v) =
      [(k, chainFlags (Cat.readsAt ws lg 0 u), chainFlags (Cat.readsAt ws lg u.length v))] := by
  simp only [PlusCatalogue.wrapOcc, wrapUnits, isLegChain_readsAt Cat ws lg hl, Bool.and_self, ↓reduceIte]

theorem wrapUnits_of_cexprNoVars : ∀ c : CExpr P.R.signature, cexprNoVars c = true → wrapUnits c = []
  | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => rfl
  | .comp f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      have hg : ∀ k g', g ≠ .comp (.occ k) g' := by
        rintro k g' rfl; simp [cexprNoVars] at h
      have : wrapUnits (CExpr.comp f g) = wrapUnits f ++ wrapUnits g := by
        cases g with
        | comp g₁ g₂ =>
            cases g₁ with
            | occ k => exact absurd rfl (hg k g₂)
            | _ => rfl
        | _ => rfl
      rw [this, wrapUnits_of_cexprNoVars f h.1, wrapUnits_of_cexprNoVars g h.2]; rfl
  | .tensor f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      show wrapUnits f ++ wrapUnits g = []
      rw [wrapUnits_of_cexprNoVars f h.1, wrapUnits_of_cexprNoVars g h.2]; rfl
  | .occ _, h | .read _, h | .select _, h => by simp [cexprNoVars] at h

/-- **The tree of a detached tree begins with no local tensor alone**: it is a composite whose first arm is not a
local tensor. -/
theorem treeMap_head (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ), Cat.treeMap ws leg i s t j = some (F, j') →
      ∃ f g, F = .comp f g ∧ ∀ k, f ≠ .occ k := by
  intro t
  refine RTree.rec
    (motive_1 := fun t => ∀ (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ),
      Cat.treeMap ws leg i s t j = some (F, j') → ∃ f g, F = .comp f g ∧ ∀ k, f ≠ .occ k)
    (motive_2 := fun cs => ∀ (j : ℕ) (F : CExpr P.R.signature) (j' : ℕ),
      Cat.forestMap ws leg i s cs j = some (F, j') → ∃ f g, F = .comp f g ∧ ∀ k, f ≠ .occ k)
    ?equality ?crossing ?readout ?corner ?nil ?cons t
  case equality =>
    intro cs ih j F j' h
    rw [PlusCatalogue.treeMap] at h
    exact ih j F j' h
  case crossing =>
    intro key p inv c ih j F j' h
    rw [treeMap_crossing] at h
    obtain ⟨cj, -, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    exact ⟨_, _, hcF.1.symm, fun k h => by cases h⟩
  case readout =>
    intro key k p d j F j' h
    rw [PlusCatalogue.treeMap] at h
    obtain ⟨e₀, he₀, hcF⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hcF
    obtain ⟨rfl, -⟩ := hcF
    cases d with
    | zero =>
        rw [PlusCatalogue.readoutMap] at he₀
        unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at he₀
        obtain ⟨kr, -, rfl⟩ := Option.map_eq_some_iff.mp he₀
        exact ⟨_, _, rfl, fun k h => by simp [PlusCatalogue.readsAt] at h⟩
    | succ d =>
        rw [PlusCatalogue.readoutMap] at he₀
        obtain ⟨xz, -, he⟩ := Option.bind_eq_some_iff.mp he₀
        obtain ⟨inner, -, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨_, _, rfl, fun k h => by cases h⟩
  case corner =>
    intro c j F j' h
    rw [PlusCatalogue.treeMap] at h; cases h
  case nil =>
    intro j F j' h
    rw [PlusCatalogue.forestMap] at h; cases h
  case cons =>
    intro t₀ rest iht ihr j F j' h
    cases rest with
    | nil =>
        rw [PlusCatalogue.forestMap] at h
        exact iht j F j' h
    | cons t₁ rest' =>
        simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨dc, hdc, tj, -, rj, -, hFeq⟩ := h
        simp only [Prod.mk.injEq] at hFeq
        refine ⟨dc, _, hFeq.1.symm, fun k hk => ?_⟩
        unfold PlusCatalogue.occAt at hdc
        obtain ⟨kd, -, rfl⟩ := Option.map_eq_some_iff.mp hdc
        cases hk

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

/-- **A listed readout leaf faces the decoder of its label** at the kit of the route: the readout is unforced and its
target flags are as many as the reads of the decoder. -/
theorem kit_readoutLeaf_aligned (ws : WordProgram)
    (leg : ℕ → ℕ → ℕ → Letter → CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hl : ∀ i j o a, legPiece (leg i j o a) = true) (i : ℕ) (s : Bool) (k p j kk : ℕ)
    (F : CExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hF : (𝒞).readoutMap ws leg i s k 0 p j = some F)
    (I : IslandPorts (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature)
    (hI : ∀ l, I.dec l = kitDec X (routeBlocks X) (routeBanks X) l) (Zw : Word) :
    ∃ e, islandBody I (.dec ((routeBlocks X).label s k) Zw) kk = some e ∧
      ReadsAlignedLen (kitForced X (routeBlocks X) (routeBanks X)) (wrapUnits F) (decoderUnits e) := by
  rw [PlusCatalogue.readoutMap] at hF
  unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at hF
  obtain ⟨kr, hkr, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp
    (kitDec_isSome X (routeBlocks X) (routeBanks X) s k (by rw [hkr]; rfl))
  refine ⟨_, islandBody_dec I _ kk Zw ((hI _).trans hkd), ?_⟩
  erw [wrapUnits_wrapOcc_chain (𝒞) ws (hl i j) kr, decoderUnits_decoderLeafC]
  refine .readout (kit_readout_not_forced X (routeBlocks X) (routeBanks X) s k kr hkr) ?_ .nil
  rw [length_chainFlags_readsAt, kitDec_output_of_readout X s hkr hkd]
  simp [plusCatalogue, flatLetter]

local notation "𝐁" => routeBlocks X
local notation "𝐕" => routeBanks X
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

set_option maxHeartbeats 1600000 in
/-- **The local tensors of the rest of a detached node face the decoders of the core of its island** at the kit of the
route, for every list of starts at auxiliary legs. -/
theorem kit_readsAligned_detached (K : RecordKit)
    (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool) (hS : StartsAux (𝒞) K r starts)
    (env : ℕ → Option (CExpr (plusDataKit X 𝐁 𝐕).R.signature)) (i : ℕ) (t : RTree) (w : ℕ)
    (incl rest r₁ tcl core : CExpr (plusDataKit X 𝐁 𝐕).R.signature)
    (hi : r.exprs.getD i (.cup 0) = .detached t w) (hcov : (𝒞).NodeCovered r.program K (.detached t w))
    (hnode : (𝒞).nodePlus r.program ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) starts) K (r.exprLegs K)
      env i (.detached t w) = some (.comp incl rest))
    (heval : evalIsland (𝒞) 𝐄 K ((𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) starts) r i t w =
      some (.tensor (.identity ((𝒞).emptyAddr r.program, false)) (.comp r₁ (.comp tcl core)))) :
    ReadsAlignedLen (kitForced X 𝐁 𝐕) (wrapUnits rest) (decoderUnits core) := by
  set lg := (𝒞).stdLegS r.program (Record.fwdOut (𝒞) K r) starts with hlg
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
  obtain ⟨e, he, hal⟩ := readsAlignedLen_treeMap (𝒞) r.program lg i ((𝒞).side m) _ _ _ _ _ _ _ _ hb
    (RTree.localWords (𝒞) ((𝒞).side m) t 2).1 _
    (fun j c hj hc => occAt_eqDup_detached (𝒞) K r hS hi hm hwire hj c hc) hdupF
    (fun k p j kk F _ hF _ _ => kit_readoutLeaf_aligned X r.program lg hpiece i ((𝒞).side m) k p j kk F hF _
      (fun l => rfl) _) t 2 0 tm j' htm (fun x hx => hx) htree hpl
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
  exact ReadsAlignedLen.append hal (.forced (kitForced_eqTwo X 𝐁 𝐕 _ hktwo) .nil)

end Kit

end SymPlGH.Paper.Section14Record
