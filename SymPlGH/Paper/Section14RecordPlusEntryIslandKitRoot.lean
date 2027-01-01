module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitPlain
public import SymPlGH.Paper.Section14RecordPlusCloseNode
public import SymPlGH.Paper.Section14RecordPlusValuePieces
public import SymPlGH.Paper.Section14RecordKitDetachedReadsMain
public import SymPlGH.Paper.Section14RecordTableLedgerKit
public import SymPlGH.Paper.Section14RecordKitDetachedReadsCross

/-!
# The root of the island comparison at the kit (Section 14.10; Lemma 14.37)

An expression of identities, cups, caps and tables expands with no variables (`expandVars_noVars`); the crossing of
the colour wire with the string of a list of ports and the identity of that string are such expressions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit

section NoVars

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression with no local tensor and no reader.** -/
def cexprNoVars : CExpr S → Bool
  | .identity _ => true
  | .cup _ => true
  | .cap _ => true
  | .table _ _ _ => true
  | .comp f g => cexprNoVars f && cexprNoVars g
  | .tensor f g => cexprNoVars f && cexprNoVars g
  | _ => false

/-- **An expression with no local tensor and no reader expands with no variables.** -/
theorem expandVars_noVars (X : CompressedExpansion S) (ws : WordProgram) :
    ∀ (c : CExpr S), cexprNoVars c = true → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ps = []
  | .identity _, _, _, _, h => by simp [CExpr.expandVars] at h; exact h.2
  | .cup _, _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h; simp only [Prod.mk.injEq] at h; exact h.2.symm
  | .cap _, _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h; simp only [Prod.mk.injEq] at h; exact h.2.symm
  | .table _ _ _, _, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h; simp only [Prod.mk.injEq] at h; exact h.2.symm
  | .comp f g, hc, E, ps, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at hc
      obtain ⟨E, ps⟩ := (⟨E, ps⟩ : (Σ u v, OExpr S u v) × List ℕ)
      obtain ⟨u, v, e⟩ := E
      obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, h₁, h₂, -, rfl⟩ := expandVars_comp_inv h
      rw [expandVars_noVars X ws f hc.1 h₁, expandVars_noVars X ws g hc.2 h₂]
      rfl
  | .tensor f g, hc, E, ps, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at hc
      obtain ⟨u, v, e⟩ := E
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, -, rfl⟩ := expandVars_tensor_inv h
      rw [expandVars_noVars X ws f hc.1 h₁, expandVars_noVars X ws g hc.2 h₂]
      rfl
  | .occ _, hc, _, _, _ | .read _, hc, _, _, _ | .select _, hc, _, _, _ => by simp [cexprNoVars] at hc

end NoVars

section Cat

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem cexprNoVars_idPorts : ∀ ps : List (ℕ × Bool), cexprNoVars (Cat.idPorts ws ps) = true
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: ps => by
      simp only [PlusCatalogue.idPorts, cexprNoVars, Bool.true_and]
      exact cexprNoVars_idPorts (_ :: ps)

theorem cexprNoVars_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), cexprNoVars (Cat.crossLeftRev ws s c ps) = true
  | [] => rfl
  | q :: rest => by
      simp only [PlusCatalogue.crossLeftRev, cexprNoVars, PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram,
        cexprNoVars_idPorts, cexprNoVars_crossLeftRev s c rest, Bool.and_self]

theorem cexprNoVars_crossLeft (s c : Bool) (ps : List (ℕ × Bool)) : cexprNoVars (Cat.crossLeft ws s c ps) = true :=
  cexprNoVars_crossLeftRev Cat ws s c ps.reverse

theorem cexprNoVars_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), cexprNoVars (Cat.crossRight ws s c ps) = true
  | [] => rfl
  | p :: ps => by
      simp only [PlusCatalogue.crossRight, cexprNoVars, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv,
        PlusCatalogue.crossProgram, cexprNoVars_idPorts, cexprNoVars_crossRight s c ps, Bool.and_self]

mutual
/-- **The items of a covered tree are in the program.** -/
theorem items_inProgram_covered (s : Bool) : ∀ (t : RTree) (l : List Item), Cat.TreeCovered ws s t → t.items = some l →
    ∀ it ∈ l, it.InProgram ws
  | .equality cs, l, hc, hl => by
      rw [PlusCatalogue.TreeCovered] at hc
      rw [RTree.items] at hl
      exact forestItems_inProgram_covered s cs l hc hl
  | .crossing _ p inv c, l, hc, hl => by
      rw [PlusCatalogue.TreeCovered] at hc
      rw [RTree.items] at hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      have ih := items_inProgram_covered s c l' hc.2 hl'
      intro it hit
      cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hit <;> rcases hit with rfl | hit | rfl <;>
        first | exact hc.1 | exact ih it hit
  | .readout _ _ p _, l, hc, hl => by
      rw [PlusCatalogue.TreeCovered] at hc
      rw [RTree.items] at hl
      obtain rfl := Option.some.inj hl
      intro it hit
      rw [List.mem_singleton.mp hit]
      exact hc.1
  | .corner _, l, hc, _ => by
      rw [PlusCatalogue.TreeCovered] at hc
      exact hc.elim

theorem forestItems_inProgram_covered (s : Bool) : ∀ (cs : RForest) (l : List Item), Cat.ForestCovered ws s cs →
    cs.items = some l → ∀ it ∈ l, it.InProgram ws
  | .nil, _, hc, _ => by rw [PlusCatalogue.ForestCovered] at hc; exact hc.elim
  | .cons t .nil, l, hc, hl => by
      rw [PlusCatalogue.ForestCovered] at hc
      rw [RForest.items] at hl
      obtain ⟨l₁, hl₁, hl⟩ := Option.bind_eq_some_iff.mp hl
      rw [RForest.items] at hl
      simp only [Option.map_some, Option.some.injEq, List.append_nil] at hl
      subst hl
      exact items_inProgram_covered s t l₁ hc hl₁
  | .cons t (.cons t' rest), l, hc, hl => by
      obtain ⟨-, hct, hcr⟩ : (Cat.eqDup s).isSome ∧ Cat.TreeCovered ws s t ∧
          Cat.ForestCovered ws s (.cons t' rest) := by
        rw [PlusCatalogue.ForestCovered] at hc <;> first | exact hc | (intro h; cases h)
      rw [RForest.items] at hl
      obtain ⟨l₁, hl₁, hl⟩ := Option.bind_eq_some_iff.mp hl
      obtain ⟨l₂, hl₂, rfl⟩ := Option.map_eq_some_iff.mp hl
      intro it hit
      rcases List.mem_append.mp hit with h | h
      · exact items_inProgram_covered s t l₁ hct hl₁ it h
      · exact forestItems_inProgram_covered s (.cons t' rest) l₂ hcr hl₂ it h
end

end Cat

section Coupons

variable {n : ℕ} {S : CouponSignature n} (p : Fin S.coupons → Prop) (X : CompressedExpansion S) (ws : WordProgram)

/-- **Every piece of an expression expands to coupons satisfying `p`.** -/
def CouponsOK : CExpr S → Prop
  | .comp f g => CouponsOK f ∧ CouponsOK g
  | .tensor f g => CouponsOK f ∧ CouponsOK g
  | c => ∀ {u v : List (Fin n)} (e : OExpr S u v) (ps : List ℕ),
      CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → Expr.AllCoupons p e

/-- **An expression whose pieces expand to coupons satisfying `p` expands to such coupons.** -/
theorem allCoupons_of_couponsOK : ∀ (c : CExpr S), CouponsOK p X ws c → ∀ {u v : List (Fin n)} (e : OExpr S u v)
    (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → Expr.AllCoupons p e
  | .comp f g, hc, u, w, e, ps, h => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, p₁, p₂, h₁, h₂, hEq, rfl⟩ := expandVars_comp_inv h
      cases hEq
      exact ⟨allCoupons_of_couponsOK f hc.1 e₁ p₁ h₁, allCoupons_of_couponsOK g hc.2 e₂ p₂ h₂⟩
  | .tensor f g, hc, u, v, e, ps, h => by
      obtain ⟨u₁, v₁, u₂, v₂, e₁, e₂, p₁, p₂, h₁, h₂, hEq, rfl⟩ := expandVars_tensor_inv h
      cases hEq
      exact ⟨allCoupons_of_couponsOK f hc.1 e₁ p₁ h₁, allCoupons_of_couponsOK g hc.2 e₂ p₂ h₂⟩
  | .occ _, hc, _, _, e, ps, h => hc e ps h
  | .read _, hc, _, _, e, ps, h => hc e ps h
  | .table _ _ _, hc, _, _, e, ps, h => hc e ps h
  | .identity _, hc, _, _, e, ps, h => hc e ps h
  | .cup _, hc, _, _, e, ps, h => hc e ps h
  | .cap _, hc, _, _, e, ps, h => hc e ps h
  | .select _, hc, _, _, e, ps, h => hc e ps h

theorem couponsOK_identity (w : ℕ × Bool) : CouponsOK p X ws (.identity w) := by
  intro u v e ps h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h, -⟩ := h
  cases h
  trivial

theorem couponsOK_occ (k : Fin S.coupons) (hk : p k) : CouponsOK p X ws (.occ k) := by
  intro u v e ps h
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨h, -⟩ := h
  cases h
  exact hk


theorem allCoupons_of_heq {u v u' v' : List (Fin n)} (e : OExpr S u v) (e' : OExpr S u' v') (hu : u = u')
    (hv : v = v') (h : HEq e e') (h' : Expr.AllCoupons p e') : Expr.AllCoupons p e := by
  subst hu hv
  cases h
  exact h'


theorem couponsOK_table (l : ℕ) (a b : ℕ × Bool)
    (hfun : ∀ (U V : Word) (e : OExpr S (U.map X.letterOf) (V.map X.letterOf)), U = portWordAt ws a →
      V = portWordAt ws b → X.table l U V = some e → Expr.AllCoupons p e) :
    CouponsOK p X ws (.table l a b) := by
  intro u v e ps h
  simp only [CExpr.expandVars, Option.map_eq_some_iff] at h
  obtain ⟨e', he', heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨heq, -⟩ := heq
  cases heq
  exact hfun _ _ e' rfl rfl he'

end Coupons

theorem wordPerm_pair_of_one {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) (a b : Fin n) (ha : σ a = 1)
    (hb : σ b = 1) : wordPerm σ [a, b] = wordPerm σ [] := by
  simp [ha, hb]

theorem comp_castSource_left {n : ℕ} {S : CouponSignature n} {u u' v w : List (Fin n)} (h : u = u')
    (f : OExpr S u v) (g : OExpr S v w) :
    Expr.comp (castSource h f) g = castSource h (Expr.comp f g) := by
  subst h; rfl

theorem sigma_castSource_eq {n : ℕ} {S : CouponSignature n} {a a' b : List (Fin n)} (h : a = a') (e : OExpr S a b) :
    (⟨a', b, castSource h e⟩ : Σ u v, OExpr S u v) = ⟨a, b, e⟩ := by
  subst h; rfl

theorem map_map_of_leftInv {m : ℕ} (f : Fin m → Letter) (lo : Letter → Fin m) (W : Word)
    (h : ∀ a ∈ W, f (lo a) = a) : (W.map lo).map f = W := by
  rw [List.map_map]
  exact (List.map_congr_left fun a ha => h a ha).trans (List.map_id _)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

local notation "𝕋" => routeTable X (routeTyping X)
local notation "𝒞" => plusCatalogue X B V
local notation "𝐐" => plusDataKit X B V

/-- **The crossing of the colour wire with the string of a list of ports at the kit** expands with no variables to the
passage block of the strand through the concatenated string. -/
theorem kit_crossLeft_value (s : Bool) (ws : WordProgram) (Y : List (ℕ × Bool)) (hb : ∀ p ∈ Y, (𝒞).PortOK ws p)
    (hold : ∀ a ∈ (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten, a.1 ∈ (𝕋).oldLetters) :
    ∃ EC : OExpr 𝐐.R.signature
        (((Y.map (portWordAt ((𝒞).plusProgram ws))).flatten ++ [kitColour X s]).map 𝐐.X.letterOf)
        ((kitColour X s :: (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten).map 𝐐.X.letterOf),
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws) ((𝒞).crossLeft ws s false Y) = some (⟨_, _, EC⟩, []) ∧
      MapRep 𝐐.R.letterDim 𝐐.R.signatureMat EC
        (crossBlockV (𝕋).q ((𝕋).pass s) (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten) := by
  have h := pieceHyps_kit X B V ws
  have c1 := cden_crossLeft h s Y hb
  have hl : ∀ W : Word, (∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) → (𝒞).Listed W := fun W hW a ha =>
    plusCatalogue_letters_mem X B V (hW a ha)
  have hsrc := crossLeftRevV_src (Cat := 𝒞) (dimE := (𝕋).alphabet.dim) s false (Y.map (portWordAt ((𝒞).plusProgram ws))).reverse
  have htgt := crossLeftRevV_tgt (Cat := 𝒞) (dimE := (𝕋).alphabet.dim) s false (Y.map (portWordAt ((𝒞).plusProgram ws))).reverse
  rw [List.reverse_reverse] at hsrc htgt
  have hA : (𝒞).Listed [kitColour X s] := fun a ha => by
    rw [List.mem_singleton.mp ha]; exact leaf_colourLetter_mem (𝒞) s false
  have hsrc' : ((𝒞).crossLeftV (𝕋).alphabet.dim s false (Y.map (portWordAt ((𝒞).plusProgram ws)))).src =
      (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten ++ [(𝒞).colourLetter s false] := hsrc
  have htgt' : ((𝒞).crossLeftV (𝕋).alphabet.dim s false (Y.map (portWordAt ((𝒞).plusProgram ws)))).tgt =
      (𝒞).colourLetter s false :: (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten := htgt
  have c2 := c1.of_eqOn (crossLeftV_eqOn X B V s _ hold)
    (by
      rw [hsrc']
      exact h.dfits ((PlusCatalogue.listed_append).mpr ⟨hl _ hold, hA⟩))
    (by
      rw [htgt']
      exact h.dfits ((PlusCatalogue.listed_cons).mpr ⟨leaf_colourLetter_mem (𝒞) s false, hl _ hold⟩))
  obtain ⟨EC, ps, hE, hm⟩ := c2
  have hps := expandVars_noVars 𝐐.X ((𝒞).plusProgram ws) _ (cexprNoVars_crossLeft (𝒞) ws s false Y) hE
  subst hps
  exact ⟨EC, hE, mapRep_of_matC EC hm⟩

/-- **The identity of the string of a list of ports at the kit** expands with no variables to the identity. -/
theorem kit_idPorts_value (ws : WordProgram) (Y : List (ℕ × Bool))
    (hold : ∀ a ∈ (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten, a.1 ∈ (𝕋).oldLetters) :
    ∃ EI : OExpr 𝐐.R.signature ((Y.map (portWordAt ((𝒞).plusProgram ws))).flatten.map 𝐐.X.letterOf)
        ((Y.map (portWordAt ((𝒞).plusProgram ws))).flatten.map 𝐐.X.letterOf),
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws) ((𝒞).idPorts ws Y) = some (⟨_, _, EI⟩, []) ∧
      Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat EI = 1 := by
  have h := pieceHyps_kit X B V ws
  have hl : (𝒞).Listed (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten := fun a ha =>
    plusCatalogue_letters_mem X B V (hold a ha)
  have c2 := (cden_idPortsV h Y).of_eqOn (idPortsV_eqOn _)
    (by rw [(idPortsV_eqOn (d := (𝕋).alphabet.dim) (Y.map (portWordAt ((𝒞).plusProgram ws)))).1]; exact h.dfits hl)
    (by rw [(idPortsV_eqOn (d := (𝕋).alphabet.dim) (Y.map (portWordAt ((𝒞).plusProgram ws)))).2.1]; exact h.dfits hl)
  obtain ⟨EI, ps, hE, hm⟩ : ∃ (EI : OExpr 𝐐.R.signature
      ((Y.map (portWordAt ((𝒞).plusProgram ws))).flatten.map 𝐐.X.letterOf)
      ((Y.map (portWordAt ((𝒞).plusProgram ws))).flatten.map 𝐐.X.letterOf)) (ps : List ℕ),
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws) ((𝒞).idPorts ws Y) = some (⟨_, _, EI⟩, ps) ∧
      MapRep 𝐐.R.letterDim 𝐐.matC EI (fun o i => if o = i then 1 else 0) := c2
  have hps := expandVars_noVars 𝐐.X ((𝒞).plusProgram ws) _ (cexprNoVars_idPorts (𝒞) ws Y) hE
  subst hps
  refine ⟨EI, hE, ?_⟩
  have hm' := mapRep_of_matC (F := fun o i => if o = i then 1 else 0) EI (fun y x => by
    rw [hm y x]; by_cases hyx : idxList 𝐐.R.letterDim _ y = idxList 𝐐.R.letterDim _ x <;> simp [hyx])
  ext y x
  refine (hm' y x).trans ?_
  rw [Matrix.one_apply]
  simp only [idxList_eq_iff]

set_option hygiene false in
local notation "𝐖" => (Y.map (portWordAt ((𝒞).plusProgram ws))).flatten

/-- **The rail of the string of a list of ports at the kit**: the crossing of the colour wire with the string beside
the dual colour wire, then the equality tensor of two legs beside the identity, is the passage block of the strand
through the string, entering on the leg `Aᵛ` and leaving on the leg `A`. -/
theorem kit_rail_value (s : Bool) (ws : WordProgram) (Y : List (ℕ × Bool)) (hb : ∀ p ∈ Y, (𝒞).PortOK ws p)
    (hold : ∀ a ∈ 𝐖, a.1 ∈ (𝕋).oldLetters) {ktwo : Fin 𝐐.R.signature.coupons} (htwo : (𝒞).eqTwo s = some ktwo) :
    ∃ (ERL : OExpr 𝐐.R.signature ([𝐐.X.letterOf ((𝒞).colourLetter s true)] ++
        (𝐖 ++ [(𝒞).colourLetter s false]).map 𝐐.X.letterOf)
        ([𝐐.X.letterOf ((𝒞).colourLetter s true)] ++ ((𝒞).colourLetter s false :: 𝐖).map 𝐐.X.letterOf))
      (ERR : OExpr 𝐐.R.signature ([𝐐.X.letterOf ((𝒞).colourLetter s true)] ++
        ((𝒞).colourLetter s false :: 𝐖).map 𝐐.X.letterOf) (𝐖.map 𝐐.X.letterOf)) (ps : List ℕ),
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws)
          (.tensor (.identity ((𝒞).colourPort ws s true)) ((𝒞).crossLeft ws s false Y)) =
        some (⟨_, _, ERL⟩, []) ∧
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws)
          (.tensor ((𝒞).wrapOcc ws ((𝒞).idLegs ws) ktwo [(𝒞).colourLetter s true, (𝒞).colourLetter s false] [])
            ((𝒞).idPorts ws Y)) = some (⟨_, _, ERR⟩, ps) ∧
      MapRep 𝐐.R.letterDim 𝐐.R.signatureMat (Expr.comp ERL ERR) (railBlockV (𝕋).q ((𝕋).pass s) 𝐖) := by
  obtain ⟨EC, hEC, hC⟩ := kit_crossLeft_value X B V s ws Y hb hold
  obtain ⟨EI, hEI, hI⟩ := kit_idPorts_value X B V ws Y hold
  have w2 := (𝒞).eqTwo_words s ktwo htwo
  have hA := leaf_colourLetter_mem (𝒞) s false
  have hAv := leaf_colourLetter_mem (𝒞) s true
  obtain ⟨E2, ps2, h2e, h2⟩ := wrapOcc_idLegs_value (𝒞) ws 𝐐.X 𝐐.R.signatureMat ktwo
    [(𝒞).colourLetter s true, (𝒞).colourLetter s false] []
    (fun a ha => by rcases List.mem_pair.mp ha with rfl | rfl; exacts [hAv, hA]) (fun a ha => absurd ha List.not_mem_nil)
    (by rw [w2.1]; rfl) (by rw [w2.2]; rfl) (kit_eqTwo_value X B V s htwo)
  have hq : 𝐐.R.letterDim (𝐐.X.letterOf ((𝒞).colourLetter s false)) = (𝕋).q := by
    rw [kitCatalogue_colourLetter]; exact kit_colour_dim X B V s false
  have hd : 𝐐.R.letterDim (𝐐.X.letterOf ((𝒞).colourLetter s true)) =
      𝐐.R.letterDim (𝐐.X.letterOf ((𝒞).colourLetter s false)) := by
    rw [hq, kitCatalogue_colourLetter]; exact kit_colour_dim X B V s true
  have hC' : MapRep 𝐐.R.letterDim 𝐐.R.signatureMat EC
      (crossBlockV (𝐐.R.letterDim (𝐐.X.letterOf ((𝒞).colourLetter s false))) ((𝕋).pass s) 𝐖) := by
    rw [hq]; exact hC
  have hm := rail_mapRep 𝐐.R.letterDim 𝐐.R.signatureMat 𝐐.X.letterOf ((𝕋).pass s) ((𝒞).colourLetter s true)
    ((𝒞).colourLetter s false) hd hC' h2 hI (by simp)
  rw [hq] at hm
  refine ⟨Expr.tensor (Expr.id _) EC, castSource (by simp) (Expr.tensor E2 EI),
    ps2.map (· + 1) ++ ([] : List ℕ).map (· + (1 + Expr.arity E2)), ?_, ?_, hm⟩
  · rw [show (𝒞).colourPort ws s true = ((𝒞).leafAddr ws ((𝒞).colourLetter s true), false) from rfl,
      expandVars_tensor_of (identity_leaf_value (𝒞) ws 𝐐.X _ hAv) hEC]
    rfl
  · rw [expandVars_tensor_of h2e hEI]
    rfl

set_option hygiene false in
local notation "𝐏𝐂𝐤" => PlainCoupon (routeLifted (plusTD X (routeTyping X) (kitExtra X B V))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).dim
  (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)).σ ((routeLifted (plusTD X (routeTyping X) (kitExtra X B V))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X B V))) (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat

/-- **The table of the crossings of `D⁺` at a word of old letters followed by the colour wire has plain coupons.** -/
theorem kit_crossTable_plain (s : Bool) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters)
    {e : OExpr 𝐐.R.signature ((Y ++ [kitColour X s]).map 𝐐.X.letterOf) ((kitColour X s :: Y).map 𝐐.X.letterOf)}
    (he : plusTableT X (routeTyping X) (kitExtra X B V) (plusTrLabel X (routeTyping X)) (Y ++ [kitColour X s])
      (kitColour X s :: Y) = some e) : Expr.AllCoupons 𝐏𝐂𝐤 e := by
  unfold plusTableT at he
  simp only [↓reduceIte] at he
  obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp (crossTable_isSome X (routeTyping X) (kitExtra X B V) s Y hY)
  rw [he₀, Option.orElse_some] at he
  obtain rfl := Option.some.inj he
  unfold crossTable at he₀
  have key : ∀ s' : Bool, crossTableS X (routeTyping X) (kitExtra X B V) s' (Y ++ [kitColour X s])
      (kitColour X s :: Y) = some e₀ → Expr.AllCoupons 𝐏𝐂𝐤 e₀ := by
    intro s' hs
    obtain ⟨Y', hu, hv, hY', e', he', hh⟩ := crossTableS_shape X (routeTyping X) (kitExtra X B V) hs
    unfold crossReadR at he'
    obtain ⟨e'', he'', rfl⟩ := Option.map_eq_some_iff.mp he'
    refine allCoupons_of_heq 𝐏𝐂𝐤 e₀ _ (by rw [hu]) (by rw [hv]) hh ?_
    simp only [Expr.AllCoupons, boundedRead, and_true]
    exact allCoupons_crossWordR_of X (routeTyping X) (kitExtra X B V) 𝐏𝐂𝐤
      (fun s c y h hy => plusPlainCoupon_cross' X (routeTyping X) (kitExtra X B V) s c true y hy h)
      s' false Y' hY' e'' he''
  cases h0 : crossTableS X (routeTyping X) (kitExtra X B V) false (Y ++ [kitColour X s]) (kitColour X s :: Y) with
  | some e1 =>
      rw [h0, Option.orElse_some] at he₀
      exact key false (h0.trans he₀)
  | none =>
      rw [h0, Option.orElse_none] at he₀
      exact key true he₀

/-- **The crossing of the colour wire with the string of a list of ports at the kit has plain coupons.** -/
theorem kit_couponsOK_crossLeftRev (s : Bool) (ws : WordProgram) :
    ∀ Y : List (ℕ × Bool), (∀ p ∈ Y, (𝒞).PortOK ws p) →
      CouponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws) ((𝒞).crossLeftRev ws s false Y)
  | [], _ => couponsOK_identity _ _ _ _
  | q :: rest, hb => by
      have hq := hb q List.mem_cons_self
      have hid : ∀ ps : List (ℕ × Bool), CouponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws) ((𝒞).idPorts ws ps) := by
        intro ps
        induction ps with
        | nil => exact couponsOK_identity _ _ _ _
        | cons x ps ih =>
            cases ps with
            | nil => exact couponsOK_identity _ _ _ _
            | cons y ps => exact ⟨couponsOK_identity _ _ _ _, ih⟩
      refine ⟨⟨hid _, ?_⟩, kit_couponsOK_crossLeftRev s ws rest (fun p hp => hb p (List.mem_cons_of_mem _ hp)),
        couponsOK_identity _ _ _ _⟩
      refine couponsOK_table _ _ _ _ _ _ fun U V e hU hV he => ?_
      have hw : ∀ after : Bool, portWordAt ((𝒞).plusProgram ws) ((𝒞).catAddr ws q.1 q.2 s false after, false) =
          if after then portWordAt ((𝒞).plusProgram ws) q ++ [(𝒞).colourLetter s false]
          else (𝒞).colourLetter s false :: portWordAt ((𝒞).plusProgram ws) q := fun after => by
        show ((𝒞).plusProgram ws).word _ = _
        rw [(𝒞).word_catAddr ws q.1 hq.1 q.2 s false after, word_portNode (Cat := 𝒞) (ws := ws) hq.1 q.2]
      rw [hw true] at hU
      rw [hw false] at hV
      simp only [↓reduceIte, Bool.false_eq_true] at hU hV
      subst hU hV
      exact kit_crossTable_plain X B V s _ (fun a ha => hq.2 a ha) he

/-- **The equality tensor of two legs of the colour wire is a plain coupon at the kit.** -/
theorem kit_plainCoupon_eqTwo (s : Bool) {k : Fin 𝐐.R.signature.coupons} (hk : (𝒞).eqTwo s = some k) : 𝐏𝐂𝐤 k := by
  have h0 := (plusCatalogue_eqTwo_eq X B V s).symm.trans hk
  unfold keyAt at h0
  split_ifs at h0 with hkey
  obtain rfl := Option.some.inj h0
  refine ⟨?_, plusPlainAt_coupon X (routeTyping X) (kitExtra X B V) _ fun h' ρ => ?_⟩
  · show wordPerm _ ((plusRD X (routeTyping X) (kitExtra X B V)).signature.input _) =
      wordPerm _ ((plusRD X (routeTyping X) (kitExtra X B V)).signature.output _)
    rw [keyCoupon_input, keyCoupon_output]
    have h1 : (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X)).σ
        (plusLo X (routeTyping X) (kitExtra X B V) ((kitColour X s).1, !(kitColour X s).2)) = 1 :=
      plusSigma_colour X (routeTyping X) (kitExtra X B V) s true
    have h2 : (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
        (starRingEnd (routeLetters X).K.K) (routePerm X)).σ
        (plusLo X (routeTyping X) (kitExtra X B V) (kitColour X s)) = 1 :=
      plusSigma_colour X (routeTyping X) (kitExtra X B V) s false
    exact wordPerm_pair_of_one _ _ _ h1 h2
  · have e : (⟨(keyCoupon X (routeTyping X) (kitExtra X B V) _ hkey.1).val, h'⟩ :
        Fin (plusCore X (routeTyping X) (kitExtra X B V)).coupons) = plusKeyIdx X (routeTyping X) (kitExtra X B V) _ hkey.1 := rfl
    rw [e]
    exact plusTD_codeNatural_eqCap X (routeTyping X) (kitExtra X B V) s hkey.1 ρ

theorem kit_couponsOK_readsAt_idLegs (ws : WordProgram) : ∀ (off : ℕ) (w : Word),
    CouponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws) ((𝒞).readsAt ws ((𝒞).idLegs ws) off w)
  | _, [] => couponsOK_identity _ _ _ _
  | off, _ :: w => ⟨couponsOK_identity _ _ _ _, kit_couponsOK_readsAt_idLegs ws (off + 1) w⟩

theorem kit_couponsOK_idPorts (ws : WordProgram) : ∀ ps : List (ℕ × Bool),
    CouponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws) ((𝒞).idPorts ws ps)
  | [] => couponsOK_identity _ _ _ _
  | [_] => couponsOK_identity _ _ _ _
  | _ :: _ :: ps => ⟨couponsOK_identity _ _ _ _, kit_couponsOK_idPorts ws (_ :: ps)⟩

theorem kit_couponsOK_wrapOcc_idLegs (ws : WordProgram) (k : Fin 𝐐.R.signature.coupons) (hk : 𝐏𝐂𝐤 k) (u v : Word) :
    CouponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws) ((𝒞).wrapOcc ws ((𝒞).idLegs ws) k u v) := by
  unfold PlusCatalogue.wrapOcc
  exact ⟨kit_couponsOK_readsAt_idLegs X B V ws 0 u, couponsOK_occ _ _ _ _ hk,
    kit_couponsOK_readsAt_idLegs X B V ws u.length v⟩

/-- **The rail of a detached node at the kit has the rail of its string**: the crossing of the colour wire with the
string beside the dual colour wire and the equality tensor of two legs beside the identity, read from `Aᵛ U A`. -/
theorem kit_root_rail (s : Bool) (ws : WordProgram) (Y : List (ℕ × Bool)) (hb : ∀ p ∈ Y, (𝒞).PortOK ws p)
    (hold : ∀ a ∈ 𝐖, a.1 ∈ (𝕋).oldLetters) {ktwo : Fin 𝐐.R.signature.coupons} (htwo : (𝒞).eqTwo s = some ktwo) :
    ∃ (WL : List (Fin 𝐐.R.letters))
      (ERL : OExpr 𝐐.R.signature ([𝐐.X.letterOf ((𝒞).colourLetter s true)] ++
        (𝐖.map 𝐐.X.letterOf ++ [𝐐.X.letterOf ((𝒞).colourLetter s false)])) WL)
      (ERR : OExpr 𝐐.R.signature WL (𝐖.map 𝐐.X.letterOf)) (ps : List ℕ),
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws)
          (.tensor (.identity ((𝒞).colourPort ws s true)) ((𝒞).crossLeft ws s false Y)) =
        some (⟨_, _, ERL⟩, []) ∧
      CExpr.expandVars 𝐐.X ((𝒞).plusProgram ws)
          (.tensor ((𝒞).wrapOcc ws ((𝒞).idLegs ws) ktwo [(𝒞).colourLetter s true, (𝒞).colourLetter s false] [])
            ((𝒞).idPorts ws Y)) = some (⟨_, _, ERR⟩, ps) ∧
      (∀ o x, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat (Expr.comp ERL ERR) o x =
        railFn 𝐐.R.letterDim (𝕋).q ((𝕋).pass s) (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X)))
          (𝐐.X.letterOf ((𝒞).colourLetter s true)) (𝐐.X.letterOf ((𝒞).colourLetter s false)) (𝐖.map 𝐐.X.letterOf)
          o x) ∧
      PlainAt (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).dim
        (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).σ
        ((routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).passage (plusTD_laws X (routeTyping X) (kitExtra X B V)))
        (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat (Expr.comp ERL ERR) := by
  obtain ⟨ERL₀, ERR, ps, h₁, h₂, hm⟩ := kit_rail_value X B V s ws Y hb hold htwo
  have cL : Expr.AllCoupons 𝐏𝐂𝐤 ERL₀ := allCoupons_of_couponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws)
    (.tensor (.identity ((𝒞).colourPort ws s true)) ((𝒞).crossLeft ws s false Y))
    ⟨couponsOK_identity _ _ _ _, kit_couponsOK_crossLeftRev X B V s ws Y.reverse
      (fun p hp => hb p (List.mem_reverse.mp hp))⟩ ERL₀ [] h₁
  have cR : Expr.AllCoupons 𝐏𝐂𝐤 ERR := allCoupons_of_couponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws)
    (.tensor ((𝒞).wrapOcc ws ((𝒞).idLegs ws) ktwo [(𝒞).colourLetter s true, (𝒞).colourLetter s false] [])
      ((𝒞).idPorts ws Y))
    ⟨kit_couponsOK_wrapOcc_idLegs X B V ws ktwo (kit_plainCoupon_eqTwo X B V s htwo) _ _,
      kit_couponsOK_idPorts X B V ws Y⟩ ERR ps h₂
  have h : [𝐐.X.letterOf ((𝒞).colourLetter s true)] ++ (𝐖 ++ [(𝒞).colourLetter s false]).map 𝐐.X.letterOf =
      [𝐐.X.letterOf ((𝒞).colourLetter s true)] ++ (𝐖.map 𝐐.X.letterOf ++ [𝐐.X.letterOf ((𝒞).colourLetter s false)]) := by
    simp
  refine ⟨_, castSource h ERL₀, ERR, ps, ?_, h₂, ?_, ?_⟩
  · rw [h₁, sigma_castSource_eq]
  · intro o x
    have hU : (𝐖.map 𝐐.X.letterOf).map (RouteCoupons.nameLetterOf (κ := routeKeyData X (routeTyping X))) = 𝐖 := by
      refine map_map_of_leftInv _ _ _ fun a ha => ?_
      exact RouteCoupons.nameLetterOf_lo (C := plusCore X (routeTyping X) (kitExtra X B V))
        (routeNames_old X (routeTyping X) _ (hold a ha))
    rw [comp_castSource_left]
    exact value_eq_railFn _ _ hU _ ((mapRep_castSource _ _ _).mpr hm) o x
  · have hc : Expr.AllCoupons 𝐏𝐂𝐤 (Expr.comp (castSource h ERL₀) ERR) :=
      ⟨(allCoupons_castSource 𝐏𝐂𝐤 h ERL₀).mpr cL, cR⟩
    exact (plainAt_of_coupons _ _ _ _ _ hc).2

theorem kit_plainCoupon_eqOne (s : Bool) {k : Fin 𝐐.R.signature.coupons} (hk : (𝒞).eqOne s = some k) : 𝐏𝐂𝐤 k := by
  have h0 : oldAt X (routeTyping X) (kitExtra X B V) (.one (kitColour X s)) [] [kitColour X s] = some k := hk
  unfold oldAt at h0
  split_ifs at h0 with hkey
  obtain rfl := Option.some.inj h0
  exact plusPlainCoupon_one X (routeTyping X) (kitExtra X B V) s hkey.1

theorem kit_plainCoupon_eqDup (s : Bool) {k : Fin 𝐐.R.signature.coupons} (hk : (𝒞).eqDup s = some k) : 𝐏𝐂𝐤 k := by
  have h0 : oldAt X (routeTyping X) (kitExtra X B V) (.dup (kitColour X s) (kitColour X s)) [kitColour X s]
      [kitColour X s, kitColour X s] = some k := hk
  unfold oldAt at h0
  split_ifs at h0 with hkey
  obtain rfl := Option.some.inj h0
  exact plusPlainCoupon_dup X (routeTyping X) (kitExtra X B V) s hkey.1

/-- **The identification of the dual colour wire with the colour wire at the kit**: an expression from `Aᵛ` to `A`
with the identity pairing as value, plain at every right lift. -/
theorem kit_cp (s : Bool) (ws : WordProgram) {ko kd kt : Fin 𝐐.R.signature.coupons} (hko : (𝒞).eqOne s = some ko)
    (hkd : (𝒞).eqDup s = some kd) (hkt : (𝒞).eqTwo s = some kt) :
    ∃ cp : OExpr 𝐐.R.signature [𝐐.X.letterOf ((𝒞).colourLetter s true)] [𝐐.X.letterOf ((𝒞).colourLetter s false)],
      (∀ o i, Expr.value 𝐐.R.letterDim 𝐐.R.signatureMat cp o i = if o.1.val = i.1.val then 1 else 0) ∧
      PlainAt (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).dim
        (routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).σ
        ((routeLifted (plusTD X (routeTyping X) (kitExtra X B V)) (rangeSection (routeLetters X).K)
          (starRingEnd (routeLetters X).K.K) (routePerm X)).passage (plusTD_laws X (routeTyping X) (kitExtra X B V)))
        (plusRD X (routeTyping X) (kitExtra X B V)).signatureMat cp := by
  have hcp : (𝒞).copyIdOpt ws s = some ((𝒞).copyIdC ws s
      ((𝒞).wrapOcc ws ((𝒞).idLegs ws) ko [] [(𝒞).colourLetter s false])
      ((𝒞).wrapOcc ws ((𝒞).idLegs ws) kd [(𝒞).colourLetter s false]
        [(𝒞).colourLetter s false, (𝒞).colourLetter s false])
      ((𝒞).wrapOcc ws ((𝒞).idLegs ws) kt [(𝒞).colourLetter s true, (𝒞).colourLetter s false] [])) := by
    simp only [PlusCatalogue.copyIdOpt, hko, hkd, PlusCatalogue.twoC, hkt, Option.bind_some, Option.map_some]
  obtain ⟨E, ps, hE, hv⟩ := kit_copyIdOpt_value X B V s ws hcp
  have hc : Expr.AllCoupons 𝐏𝐂𝐤 E := allCoupons_of_couponsOK 𝐏𝐂𝐤 𝐐.X ((𝒞).plusProgram ws)
    ((𝒞).copyIdC ws s ((𝒞).wrapOcc ws ((𝒞).idLegs ws) ko [] [(𝒞).colourLetter s false])
      ((𝒞).wrapOcc ws ((𝒞).idLegs ws) kd [(𝒞).colourLetter s false]
        [(𝒞).colourLetter s false, (𝒞).colourLetter s false])
      ((𝒞).wrapOcc ws ((𝒞).idLegs ws) kt [(𝒞).colourLetter s true, (𝒞).colourLetter s false] []))
    ⟨⟨couponsOK_identity _ _ _ _, kit_couponsOK_wrapOcc_idLegs X B V ws ko (kit_plainCoupon_eqOne X B V s hko) _ _,
      kit_couponsOK_wrapOcc_idLegs X B V ws kd (kit_plainCoupon_eqDup X B V s hkd) _ _⟩,
      kit_couponsOK_wrapOcc_idLegs X B V ws kt (kit_plainCoupon_eqTwo X B V s hkt) _ _, couponsOK_identity _ _ _ _⟩
    E ps hE
  refine ⟨E, fun o i => ?_, (plainAt_of_coupons _ _ _ _ _ hc).2⟩
  refine (hv o i).trans ?_
  obtain ⟨o, ⟨⟩⟩ := o
  obtain ⟨i, ⟨⟩⟩ := i
  show (if [o.val] = [i.val] then (1 : (routeLetters X).K.K) else 0) = _
  simp only [List.cons.injEq, and_true]
  by_cases h : (o : ℕ) = i <;> simp only [h, ite_true, ite_false] <;> rfl

end Kit

end SymPlGH.Paper.Section14Record
