module

public import SymPlGH.Paper.Section14PlusDetachedForestCore
public import SymPlGH.Paper.Section14PlusDetachedForestKeys
public import SymPlGH.Paper.Section14PlusDetachedForestValue
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC3BendExp

/-!
# Several further subtrees of an equality tensor of a detached tree (proof of Lemma 14.36, with Lemma 14.43)

The disc of several further subtrees is the equality tensor of three legs with the cup of the colour between its two
further legs, followed by the discs of the further subtrees and of the first (`eqDisc`); their tree map is the equality
tensor followed by the two tree maps side by side. Where the discs of the subtrees simulate their bent maps, the disc of
the forest simulates its bent map (`forestConsCase_of`): the bent maps of the subtrees replace their discs, and the
computation of `forest_core` compares the result with the bent map of the forest, the free parts through the value of
the free part of the forest (`forestFree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

/-! ## Expansions -/

section Expansions

variable {n : ℕ} {S : CouponSignature n} (X : CompressedExpansion S) (ws' : WordProgram)

theorem expand_comp_some {f g : CExpr S} {u v v' w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v' w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨v', w, eg⟩, pg)) (h : v' = v) :
    CExpr.expandVars X ws' (.comp f g) =
      some (⟨u, w, Expr.comp ef (castSource h eg)⟩, armCoords (Expr.arity ef) pf pg) := by
  simp only [CExpr.expandVars, hf, hg, dite_eq_left_of_eq_true (eq_true h)]
  rfl

theorem expand_comp_some' {f g : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨v, w, eg⟩, pg)) :
    CExpr.expandVars X ws' (.comp f g) = some (⟨u, w, Expr.comp ef eg⟩, armCoords (Expr.arity ef) pf pg) :=
  expand_comp_some X ws' hf hg rfl

theorem expand_tensor_some {f g : CExpr S} {u v u' v' : List (Fin n)} {ef : Expr S u v} {eg : Expr S u' v'}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨u', v', eg⟩, pg)) :
    CExpr.expandVars X ws' (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor ef eg⟩, armCoords (Expr.arity ef) pf pg) := by
  simp only [CExpr.expandVars, hf, hg]
  rfl

end Expansions

variable {d : ℕ}

theorem keyCodesL_heq {n : ℕ} {S : CouponSignature n} (Dt : PTData S d) (ρ : Dt.H) {u v u' v' : List (Fin n)}
    {e : Expr S u v} {e' : Expr S u' v'} (hu : u = u') (hv : v = v') (h : HEq e e')
    (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (ps : List ℕ) :
    Dt.keyCodesL ρ e α ks ps = Dt.keyCodesL ρ e' α ks ps := by
  subst hu hv
  cases eq_of_heq h
  rfl

theorem regTrivial_castSource {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} (ρ : Dt.H) {u u' v : List (Fin n)}
    (h : u = u') {e : Expr S u v} (he : RegTrivial Dt ρ e) : RegTrivial Dt ρ (castSource h e) := by
  subst h
  exact he

section Keys

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws' : WordProgram} (Dt : PTData S d)

theorem keys_comp_nil {f g : CExpr S} {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u, v, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨v, w, eg⟩, pg)) (kf : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.keyCodesL ρ (Expr.comp ef eg) α kf (armCoords (Expr.arity ef) pf pg) =
      nodeCodes (Expr.arity ef) (Dt.keyCodesL ρ ef α kf pf) noCodes := by
  have h := keys_comp_nodeCodes Dt hf hg kf [] hk ρ α
  rw [List.append_nil, keyCodesL_nil] at h
  exact h

theorem keys_tensor_nilR {f g : CExpr S} {u₁ v₁ u₂ v₂ : List (Fin n)} {ef : Expr S u₁ v₁} {eg : Expr S u₂ v₂}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u₁, v₁, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨u₂, v₂, eg⟩, pg)) (kf : List PlusVarKey)
    (hk : plusVarCount f = kf.length) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.keyCodesL ρ (Expr.tensor ef eg) α kf (armCoords (Expr.arity ef) pf pg) =
      nodeCodes (Expr.arity ef) (Dt.keyCodesL (@leftLift n Dt.H Dt.grp Dt.σ v₂ ρ) ef α kf pf) noCodes := by
  have h := keys_tensor_nodeCodes Dt hf hg kf [] hk ρ α
  rw [List.append_nil, keyCodesL_nil] at h
  exact h

theorem keys_tensor_nilL {f g : CExpr S} {u₁ v₁ u₂ v₂ : List (Fin n)} {ef : Expr S u₁ v₁} {eg : Expr S u₂ v₂}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws' f = some (⟨u₁, v₁, ef⟩, pf))
    (hg : CExpr.expandVars X ws' g = some (⟨u₂, v₂, eg⟩, pg)) (kg : List PlusVarKey)
    (hk : plusVarCount f = 0) (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) :
    Dt.keyCodesL ρ (Expr.tensor ef eg) α kg (armCoords (Expr.arity ef) pf pg) =
      nodeCodes (Expr.arity ef) noCodes (Dt.keyCodesL ρ eg α kg pg) := by
  have h := keys_tensor_nodeCodes Dt hf hg [] kg hk ρ α
  rw [List.nil_append, keyCodesL_nil] at h
  exact h

end Keys

section Casts

variable {n : ℕ} {S : CouponSignature n}

/-- Retype the target of an expression along an equality of words. -/
def castTgtF {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) : Expr S u v' := h ▸ e

theorem heq_castTgtF {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) : HEq (castTgtF h e) e := by
  subst h; rfl

theorem regTrivial_castTgtF {Dt : PTData S d} (ρ : Dt.H) {u v v' : List (Fin n)} (h : v = v') {e : Expr S u v}
    (he : RegTrivial Dt ρ e) : RegTrivial Dt ρ (castTgtF h e) := by
  subst h; exact he

theorem comp_eq_of_heq {u m m' w : List (Fin n)} {f : Expr S u m} {g : Expr S m w} {f' : Expr S u m'}
    {g' : Expr S m' w} (hm : m = m') (hf : HEq f f') (hg : HEq g g') : Expr.comp f g = Expr.comp f' g' := by
  subst hm
  cases eq_of_heq hf; cases eq_of_heq hg; rfl

theorem heq_cupY {a' a yr yt m m' : List (Fin n)} (IYr : Expr S yr yr) (IYt : Expr S yt yt) (cup : Expr S [] m)
    (cup' : Expr S [] m') (hm : m = m') (h : HEq cup cup') :
    HEq (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor IYr (Expr.tensor cup IYt)) (Expr.id a)))
      (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor IYr (Expr.tensor cup' IYt)) (Expr.id a))) := by
  subst hm
  cases eq_of_heq h
  rfl

end Casts

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The word of the letters of the datum of a list of ports. -/
abbrev portsWordX (X : CompressedExpansion P.R.signature) (Y : List (ℕ × Bool)) : List (Fin P.R.letters) :=
  (Y.flatMap (portWordAt (Cat.plusProgram ws))).map X.letterOf

/-- The word of the letters of the datum of the colour wire of a side or of its dual. -/
abbrev colW (X : CompressedExpansion P.R.signature) (s c : Bool) : List (Fin P.R.letters) :=
  (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s c)).map X.letterOf

theorem colW_eq (X : CompressedExpansion P.R.signature) (s c : Bool) :
    colW Cat ws X s c = [X.letterOf (Cat.colourLetter s c)] := by
  simp [colW, portWordAt, PlusCatalogue.colourPort, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]

theorem expand_idPorts (X : CompressedExpansion P.R.signature) (dim : Fin P.R.letters → ℕ)
    {𝕜 : Type} [CommRing 𝕜]
    (mat : ∀ k, Matrix (WordIdx dim (P.R.signature.output k)) (WordIdx dim (P.R.signature.input k)) 𝕜) :
    ∀ Y : List (ℕ × Bool), ∃ (w : List (Fin P.R.letters)) (e : Expr P.R.signature w w),
      CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws Y) = some (⟨w, w, e⟩, []) ∧
        w = portsWordX Cat ws X Y ∧ Expr.value dim mat e = 1
  | [] => ⟨_, _, rfl, by simp [portWordAt, PlusCatalogue.word_emptyAddr], rfl⟩
  | [p] => ⟨_, _, rfl, by simp [portsWordX], rfl⟩
  | p :: q :: ps => by
      obtain ⟨w, e, he, hw, hv⟩ := expand_idPorts X dim mat (q :: ps)
      refine ⟨(portWordAt (Cat.plusProgram ws) p).map X.letterOf ++ w,
        Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) p).map X.letterOf)) e, ?_, ?_, ?_⟩
      · rw [show Cat.idPorts ws (p :: q :: ps) = .tensor (.identity p) (Cat.idPorts ws (q :: ps)) from rfl,
          expand_tensor_some X _ rfl he]
        rfl
      · rw [hw]
        simp [portsWordX]
      · simp only [Expr.value, hv, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem forest_dualItems_append (l₁ l₂ : List Item) : dualItems (l₁ ++ l₂) = dualItems l₂ ++ dualItems l₁ := by
  simp [dualItems]

theorem forest_ports_append (l₁ l₂ : List Item) : Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
  simp [PlusCatalogue.ports]

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature) (i : ℕ) (s : Bool)

/-- **The case of several further subtrees**: where the discs of the first subtree and of the rest simulate their bent
maps, so does the disc of the forest, given the words of the crossings of the colour with a string, the words of the
tree maps, and the value of the free part of the forest. -/
theorem forestConsCase_of (hD : DetHyps Cat ws Dt X s)
    (hportF : ∀ (cs : RForest) (l : List Item), cs.items = some l → cs.NodesBelow ws.length →
      ∀ q ∈ Cat.ports ws (dualItems l), Cat.PortOK ws q)
    (hCL : ∀ (Y : List (ℕ × Bool)), (∀ q ∈ Y, Cat.PortOK ws q) →
      CExpr.Typed X (Cat.plusProgram ws) (Cat.crossLeft ws s false Y)
        (portsWordX Cat ws X Y ++ colW Cat ws X s false) (colW Cat ws X s false ++ portsWordX Cat ws X Y))
    (hTM : ∀ (t : RTree) (j : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item) {u v : List (Fin P.R.letters)}
      (e : Expr P.R.signature u v) (ps : List ℕ), Cat.treeMap ws leg i s t j = some (φ, j'') → t.items = some l →
        t.NodesBelow ws.length → RTree.SpellsV Cat ws s t → CExpr.expandVars X (Cat.plusProgram ws) φ = some (⟨u, v, e⟩, ps) →
          u = colW Cat ws X s false ∧ v = portsWordX Cat ws X (Cat.ports ws (dualItems l)))
    (hFM : ∀ (cs : RForest) (j : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item) {u v : List (Fin P.R.letters)}
      (e : Expr P.R.signature u v) (ps : List ℕ), Cat.forestMap ws leg i s cs j = some (φ, j'') → cs.items = some l →
        cs.NodesBelow ws.length → RForest.SpellsV Cat ws s cs → CExpr.expandVars X (Cat.plusProgram ws) φ = some (⟨u, v, e⟩, ps) →
          u = colW Cat ws X s false ∧ v = portsWordX Cat ws X (Cat.ports ws (dualItems l)))
    (hval : ∀ (Yr Yt : List (ℕ × Bool)), (∀ q ∈ Yr ++ Yt, Cat.PortOK ws q) → ∀ {u v u' v' : List (Fin P.R.letters)} (E : Expr P.R.signature u v)
      (E' : Expr P.R.signature u' v') (ps ps' : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (forestFree Cat ws s Yr Yt) = some (⟨u, v, E⟩, ps) →
      CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s (Yr ++ Yt)) = some (⟨u', v', E'⟩, ps') →
        u = u' ∧ v = v' ∧ HEq (Expr.value Dt.dim Dt.mat E) (Expr.value Dt.dim Dt.mat E')) :
    ForestConsCase Cat ws leg Dt X i s := by
  intro t t' rest j IHt IHr G Δ j' φ j'' l hΔ hφ hl hb hsp
  simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hΔ
  obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl, rfl⟩ := hΔ
  simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hφ
  obtain ⟨dup', hdup', tφ, htφ, rφ, hrφ, rfl, rfl⟩ := hφ
  rw [hdup] at hdup'
  cases hdup'
  simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
  obtain ⟨lt, hlt, lr, hlr, rfl⟩ := hl
  have hlr' : (RForest.cons t' rest).items = some lr := by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact hlr
  obtain ⟨hvt, htj2⟩ := detTree_keys Cat ws leg i s t (j + 1) _ tj.1 tj.2 htj
  obtain ⟨hvr, hrj2⟩ := detForest_keys Cat ws leg i s (.cons t' rest) tj.2 G rj.1 rj.2 hrj
  obtain ⟨hφtc, hφt2⟩ := plusVarCount_treeMap Cat ws leg i s t (j + 1) htφ
  have hc : tφ.2 = tj.2 := hφt2.trans htj2.symm
  rw [hc] at hrφ
  obtain ⟨hφrc, -⟩ := plusVarCount_forestMap Cat ws leg i s (.cons t' rest) tj.2 hrφ
  have hitems : (RForest.cons t (RForest.cons t' rest)).items = some (lt ++ lr) := by
    show (t.items.bind fun l => (RForest.cons t' rest).items.map (l ++ ·)) = _
    rw [hlt, hlr']
    rfl
  have hportY := hportF _ _ hitems hb
  have IHt' := IHt (j + 1) _ tj.1 tj.2 tφ.1 tφ.2 lt htj htφ hlt hb.1 hsp.1
  have IHr' := IHr tj.2 G rj.1 rj.2 rφ.1 rφ.2 lr hrj hrφ hlr' hb.2 hsp.2
  have hK : (forestKeys Cat leg i s (.cons t (.cons t' rest)) j).1 =
      occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] ++
        ((forestKeys Cat leg i s (.cons t' rest) tj.2).1 ++ (treeKeys Cat leg i s t (j + 1)).1) := by
    rw [htj2]
    show _ ++ _ ++ _ = _
    rw [List.append_assoc]
  rw [hK, forest_dualItems_append, forest_ports_append]
  intro uT vT uD vD eT eD psT psD hT hDx
  -- the bent map of the forest, arm by arm
  rw [show bentE Cat ws s (Cat.ports ws (dualItems lr) ++ Cat.ports ws (dualItems lt)) (.comp dup (.tensor rφ.1 tφ.1)) =
    .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (.comp dup (.tensor rφ.1 tφ.1))
      (.identity (Cat.colourPort ws s false))))
      (bentFree Cat ws s (Cat.ports ws (dualItems lr) ++ Cat.ports ws (dualItems lt))) from rfl] at hT
  obtain ⟨vA, eA, eF, pA, pF, hA, hF, rfl, rfl⟩ := cexpand_comp_inv hT
  obtain ⟨u₁, v₁, u₂, v₂, eI1, eR, pI1, pR, rfl, rfl, hI1, hR, heA, rfl⟩ := cexpand_tensor_inv hA
  obtain ⟨hI1E, rfl⟩ := expand_identity X _ _ hI1
  obtain ⟨rfl, hI1E⟩ := Sigma.mk.inj_iff.mp hI1E
  obtain ⟨rfl, hI1E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hI1E)
  cases eq_of_heq hI1E
  obtain ⟨u₃, v₃, u₄, v₄, eΦ, eI2, pΦ, pI2, rfl, rfl, hΦ, hI2, heR, rfl⟩ := cexpand_tensor_inv hR
  obtain ⟨hI2E, rfl⟩ := expand_identity X _ _ hI2
  obtain ⟨rfl, hI2E⟩ := Sigma.mk.inj_iff.mp hI2E
  obtain ⟨rfl, hI2E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hI2E)
  cases eq_of_heq hI2E
  obtain ⟨vd, edup, eφφ, pdup, pφφ, hdupE, hφφ, rfl, rfl⟩ := cexpand_comp_inv hΦ
  obtain ⟨ur, yr, ut, yt, eφr, eφt, pφr, pφt, rfl, rfl, hφr, hφt, heφφ, rfl⟩ := cexpand_tensor_inv hφφ
  cases eq_of_heq heφφ
  cases eq_of_heq heR
  cases eq_of_heq heA
  obtain ⟨rfl, rfl⟩ := hFM _ _ _ _ lr eφr pφr hrφ hlr' hb.2 hsp.2 hφr
  obtain ⟨rfl, rfl⟩ := hTM _ _ _ _ lt eφt pφt htφ hlt hb.1 hsp.1 hφt
  -- the strings of the further subtrees and of the first
  have hY := hportY
  rw [forest_dualItems_append, forest_ports_append] at hY
  have hYr : ∀ q ∈ Cat.ports ws (dualItems lr), Cat.PortOK ws q := fun q hq => hY q (List.mem_append_left _ hq)
  have hYt : ∀ q ∈ Cat.ports ws (dualItems lt), Cat.PortOK ws q := fun q hq => hY q (List.mem_append_right _ hq)
  -- the cap of the colour, from the free part of the bent map of the forest
  have hF' := hF
  unfold bentFree at hF'
  obtain ⟨m, e1, e2, p1, p2, h1, h2, -, -⟩ := cexpand_comp_inv hF'
  obtain ⟨c1, c2, c3, c4, ecap, eIY, pcap, pIY, -, -, hcap, -, -, -⟩ := cexpand_tensor_inv h2
  have hcap' := hcap
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hcap'
  obtain ⟨ecap₀, -, hcapE, rfl⟩ := hcap'
  obtain ⟨rfl, hcapE⟩ := Sigma.mk.inj_iff.mp hcapE
  obtain ⟨rfl, hcapE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hcapE)
  cases eq_of_heq hcapE
  -- the crossings and the identities of the two strings
  obtain ⟨eCLr, pCLr, hCLr⟩ := hCL _ hYr
  obtain ⟨eCLt, pCLt, hCLt⟩ := hCL _ hYt
  obtain ⟨wr, eIYr, hIYr, rfl, hvIYr⟩ := expand_idPorts Cat ws X Dt.dim Dt.mat (Cat.ports ws (dualItems lr))
  obtain ⟨wt, eIYt, hIYt, rfl, hvIYt⟩ := expand_idPorts Cat ws X Dt.dim Dt.mat (Cat.ports ws (dualItems lt))
  have hcapw : (WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)) ++
      portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf =
      colW Cat ws X s true ++ colW Cat ws X s false := by
    have hW : portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false) = [Cat.colourLetter s false] := by
      simp [portWordAt, PlusCatalogue.colourPort, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s false)]
    rw [colW_eq, colW_eq, hW]
    simp [WordNode.dualWord, PlusCatalogue.colourLetter]
  -- the free parts and the bent maps of the two subtrees
  have hI1' : CExpr.expandVars X (Cat.plusProgram ws) (.identity (Cat.colourPort ws s true)) =
      some (⟨colW Cat ws X s true, colW Cat ws X s true, Expr.id (colW Cat ws X s true)⟩, []) := rfl
  have hI2' : CExpr.expandVars X (Cat.plusProgram ws) (.identity (Cat.colourPort ws s false)) =
      some (⟨colW Cat ws X s false, colW Cat ws X s false, Expr.id (colW Cat ws X s false)⟩, []) := rfl
  have hcwr : (WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)) ++
      portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        portsWordX Cat ws X (Cat.ports ws (dualItems lr)) =
      colW Cat ws X s true ++ (colW Cat ws X s false ++ portsWordX Cat ws X (Cat.ports ws (dualItems lr))) := by
    rw [hcapw, List.append_assoc]
  have hcwt : (WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)) ++
      portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf ++
        portsWordX Cat ws X (Cat.ports ws (dualItems lt)) =
      colW Cat ws X s true ++ (colW Cat ws X s false ++ portsWordX Cat ws X (Cat.ports ws (dualItems lt))) := by
    rw [hcapw, List.append_assoc]
  have hQr := expand_comp_some X _ (expand_tensor_some X _ hI1' hCLr) (expand_tensor_some X _ hcap hIYr) hcwr
  have hQt := expand_comp_some X _ (expand_tensor_some X _ hI1' hCLt) (expand_tensor_some X _ hcap hIYt) hcwt
  have hBr := expand_comp_some' X _ (expand_tensor_some X _ hI1' (expand_tensor_some X _ hφr hI2')) hQr
  have hBt := expand_comp_some' X _ (expand_tensor_some X _ hI1' (expand_tensor_some X _ hφt hI2')) hQt
  -- the disc of the forest, arm by arm
  rw [show flatten Cat ws (Disc.term (plusKinds Cat ws) (eqDisc Cat ws s dup rj.1 tj.1)) =
    .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (.comp dup (.tensor
      (.identity (Cat.colourPort ws s false)) (.tensor (.cup (Cat.colourPort ws s false))
        (.identity (Cat.colourPort ws s false))))) (.identity (Cat.colourPort ws s false))))
      (.tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) rj.1))
        (.tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) tj.1)) (.identity (Cat.emptyAddr ws, false)))) from rfl]
    at hDx
  obtain ⟨vL, eL, eB, pL, pB, hLx, hBx, rfl, rfl⟩ := cexpand_comp_inv hDx
  obtain ⟨y₁, y₂, y₃, y₄, eJ1, eR', pJ1, pR', rfl, rfl, hJ1, hR', heL, rfl⟩ := cexpand_tensor_inv hLx
  rw [hI1'] at hJ1
  simp only [Option.some.injEq, Prod.mk.injEq] at hJ1
  obtain ⟨hJ1E, rfl⟩ := hJ1
  obtain ⟨rfl, hJ1E⟩ := Sigma.mk.inj_iff.mp hJ1E
  obtain ⟨rfl, hJ1E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hJ1E)
  cases eq_of_heq hJ1E
  obtain ⟨y₅, y₆, y₇, y₈, eΦD, eJ2, pΦD, pJ2, rfl, rfl, hΦD, hJ2, heR', rfl⟩ := cexpand_tensor_inv hR'
  rw [hI2'] at hJ2
  simp only [Option.some.injEq, Prod.mk.injEq] at hJ2
  obtain ⟨hJ2E, rfl⟩ := hJ2
  obtain ⟨rfl, hJ2E⟩ := Sigma.mk.inj_iff.mp hJ2E
  obtain ⟨rfl, hJ2E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hJ2E)
  cases eq_of_heq hJ2E
  obtain ⟨vc, edupD, eCUP, pdupD, pCUP, hdupD, hCUP, rfl, rfl⟩ := cexpand_comp_inv hΦD
  rw [hdupE] at hdupD
  simp only [Option.some.injEq, Prod.mk.injEq] at hdupD
  obtain ⟨hdE, rfl⟩ := hdupD
  obtain ⟨rfl, hdE⟩ := Sigma.mk.inj_iff.mp hdE
  obtain ⟨rfl, hdE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hdE)
  cases eq_of_heq hdE
  obtain ⟨y₉, y₁₀, y₁₁, y₁₂, eJ3, eCUP', pJ3, pCUP', hy9, rfl, hJ3, hCUP', heCUP, rfl⟩ := cexpand_tensor_inv hCUP
  rw [hI2'] at hJ3
  simp only [Option.some.injEq, Prod.mk.injEq] at hJ3
  obtain ⟨hJ3E, rfl⟩ := hJ3
  obtain ⟨rfl, hJ3E⟩ := Sigma.mk.inj_iff.mp hJ3E
  obtain ⟨rfl, hJ3E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hJ3E)
  cases eq_of_heq hJ3E
  obtain ⟨y₁₃, y₁₄, y₁₅, y₁₆, ecupD, eJ4, pc, pJ4, rfl, rfl, hcupD, hJ4, heC, rfl⟩ := cexpand_tensor_inv hCUP'
  rw [hI2'] at hJ4
  simp only [Option.some.injEq, Prod.mk.injEq] at hJ4
  obtain ⟨hJ4E, rfl⟩ := hJ4
  obtain ⟨rfl, hJ4E⟩ := Sigma.mk.inj_iff.mp hJ4E
  obtain ⟨rfl, hJ4E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hJ4E)
  cases eq_of_heq hJ4E
  have hcupD' := hcupD
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hcupD'
  obtain ⟨ecup₀, -, hcupE, rfl⟩ := hcupD'
  obtain ⟨rfl, hcupE⟩ := Sigma.mk.inj_iff.mp hcupE
  obtain ⟨rfl, hcupE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hcupE)
  cases eq_of_heq hcupE
  cases eq_of_heq heC
  cases eq_of_heq heCUP
  cases eq_of_heq heR'
  cases eq_of_heq heL
  obtain ⟨w₁, x₁, w₂, x₂, eΔr, eB', pΔr, pB', hwB, rfl, hΔr, hB', heB, rfl⟩ := cexpand_tensor_inv hBx
  obtain ⟨w₃, x₃, w₄, x₄, eΔt, eJ, pΔt, pJ, rfl, rfl, hΔt, hJ, heB', rfl⟩ := cexpand_tensor_inv hB'
  cases eq_of_heq heB'
  obtain ⟨hJE, rfl⟩ := expand_identity X _ _ hJ
  obtain ⟨rfl, hJE⟩ := Sigma.mk.inj_iff.mp hJE
  obtain ⟨rfl, hJE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hJE)
  cases eq_of_heq hJE
  -- the subtrees: their discs simulate their bent maps
  obtain ⟨rfl, rfl, hIHr⟩ := IHr' _ _ _ _ _ eΔr _ pΔr hBr hΔr
  obtain ⟨rfl, rfl, hIHt⟩ := IHt' _ _ _ _ _ eΔt _ pΔt hBt hΔt
  -- words and permutations
  let _ := Dt.grp
  have hσc : ∀ c, Dt.σ (X.letterOf (Cat.colourLetter s c)) = 1 := hD.sigma_colour
  have hpa : wordPerm Dt.σ (colW Cat ws X s false) = 1 := by
    rw [colW_eq]; simp [wordPerm, hσc]
  have hpa' : wordPerm Dt.σ (colW Cat ws X s true) = 1 := by
    rw [colW_eq]; simp [wordPerm, hσc]
  have hwJ : List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)) = [] := by
    simp [portWordAt, PlusCatalogue.word_emptyAddr]
  have hcw : List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false) ++
      WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false))) =
      colW Cat ws X s false ++ colW Cat ws X s true := by
    have hW : portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false) = [Cat.colourLetter s false] := by
      simp [portWordAt, PlusCatalogue.colourPort, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s false)]
    rw [colW_eq, colW_eq, hW]
    simp [WordNode.dualWord, PlusCatalogue.colourLetter]
  -- the value of the free part of the forest
  have hmid : (colW Cat ws X s true ++ (portsWordX Cat ws X (Cat.ports ws (dualItems lr)) ++ colW Cat ws X s false)) ++
      (colW Cat ws X s true ++ (portsWordX Cat ws X (Cat.ports ws (dualItems lt)) ++ colW Cat ws X s false)) =
      colW Cat ws X s true ++ ((portsWordX Cat ws X (Cat.ports ws (dualItems lr)) ++
        (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false) ++
          WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false))) ++
        portsWordX Cat ws X (Cat.ports ws (dualItems lt)))) ++ colW Cat ws X s false) := by
    rw [hcw]; simp
  have hff : CExpr.expandVars X (Cat.plusProgram ws) (forestFree Cat ws s (Cat.ports ws (dualItems lr))
      (Cat.ports ws (dualItems lt))) = _ :=
    expand_comp_some X _ (expand_tensor_some X _ hI1' (expand_tensor_some X _
      (expand_tensor_some X _ hIYr (expand_tensor_some X _ hcupD hIYt)) hI2')) (expand_tensor_some X _ hQr hQt) hmid
  obtain ⟨-, rfl, hvalE⟩ := hval _ _ hY _ eF _ pF hff hF
  -- the facts of the computation
  have hσcore : wordPerm Dt.σ (portsWordX Cat ws X (Cat.ports ws (dualItems lt)) ++ colW Cat ws X s false) =
      wordPerm Dt.σ ((colW Cat ws X s false ++ colW Cat ws X s true) ++
        (portsWordX Cat ws X (Cat.ports ws (dualItems lt)) ++ colW Cat ws X s false)) := by
    simp only [wordPerm_append, hpa, hpa', one_mul, mul_one]
  have hcupR : ∀ μ, RegTrivial Dt μ (castTgtF hcw ecup₀) := fun μ =>
    regTrivial_castTgtF μ hcw (hD.cup_regTrivial _ _ ecup₀ [] hcupD μ)
  have hQtR : ∀ μ, RegTrivial Dt μ
      (Expr.comp (Expr.tensor (Expr.id (colW Cat ws X s true)) eCLt) (castSource hcwt (Expr.tensor ecap₀ eIYt))) :=
    fun μ => regTrivial_comp μ
      (regTrivial_tensor μ (regTrivial_of_value_one _ rfl) (hD.crossLeft_regTrivial _ _ _ eCLt pCLt hCLt μ)
        (by simp only [wordPerm_append, hpa, one_mul, mul_one]))
      (regTrivial_castSource μ hcwt (regTrivial_tensor μ (hD.cap_regTrivial _ _ ecap₀ [] hcap _)
        (regTrivial_of_value_one μ hvIYt) rfl))
  have hQtp : wordPerm Dt.σ (colW Cat ws X s true ++
      (portsWordX Cat ws X (Cat.ports ws (dualItems lt)) ++ colW Cat ws X s false)) =
      wordPerm Dt.σ ([] ++ portsWordX Cat ws X (Cat.ports ws (dualItems lt))) := by
    simp only [wordPerm_append, hpa, hpa', one_mul, mul_one, List.nil_append]
  -- the assembly
  refine ⟨rfl, by rw [hwJ]; simp, fun ρ α => ?_⟩
  have hkd := plusVarCount_occAt Cat ws hdup
  have hkTop : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (.comp dup (.tensor rφ.1 tφ.1))
      (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) =
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] ++
        ((forestKeys Cat leg i s (.cons t' rest) tj.2).1 ++ (treeKeys Cat leg i s t (j + 1)).1)).length := by
    simp [plusVarCount, hkd, hφrc, hφtc]
  have hkΦ : plusVarCount (.comp dup (.tensor rφ.1 tφ.1) : CExpr P.R.signature) =
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] ++
        ((forestKeys Cat leg i s (.cons t' rest) tj.2).1 ++ (treeKeys Cat leg i s t (j + 1)).1)).length := by
    simp [plusVarCount, hkd, hφrc, hφtc]
  have hkL : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (.tensor (.comp dup (.tensor
      (.identity (Cat.colourPort ws s false)) (.tensor (.cup (Cat.colourPort ws s false))
        (.identity (Cat.colourPort ws s false))))) (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) =
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]).length := by
    simp [plusVarCount, hkd]
  have hkΦD : plusVarCount (.comp dup (.tensor (.identity (Cat.colourPort ws s false))
      (.tensor (.cup (Cat.colourPort ws s false)) (.identity (Cat.colourPort ws s false)))) : CExpr P.R.signature) =
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]).length := by
    simp [plusVarCount, hkd]
  rw [keys_comp_nil Dt hA hF _ hkTop ρ α, keys_tensor_nilL Dt hI1 hR _ rfl ρ α, keys_tensor_nilR Dt hΦ hI2 _ hkΦ ρ α,
    keys_comp_nodeCodes Dt hdupE hφφ _ _ hkd _ α, keys_tensor_nodeCodes Dt hφr hφt _ _ hφrc _ α,
    keys_comp_nodeCodes Dt hLx hBx _ _ hkL ρ α, keys_tensor_nilL Dt hI1' hR' _ rfl ρ α,
    keys_tensor_nilR Dt hΦD hI2' _ hkΦD ρ α, keys_comp_nil Dt hdupE hCUP _ hkd _ α]
  -- the discs replaced by the bent maps
  have hlr : leftLift Dt.σ (colW Cat ws X s false)
      (leftLift Dt.σ (([] ++ portsWordX Cat ws X (Cat.ports ws (dualItems lt))) ++
        List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) =
      leftLift Dt.σ (portsWordX Cat ws X (Cat.ports ws (dualItems lt))) (leftLift Dt.σ (colW Cat ws X s false) ρ) := by
    rw [hwJ]; simp only [leftLift, wordPerm_append, hpa, wordPerm_nil, inv_one, one_mul, List.nil_append]
  have hlt : leftLift Dt.σ (colW Cat ws X s false)
      (leftLift Dt.σ (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) =
      leftLift Dt.σ (colW Cat ws X s false) ρ := by
    rw [hwJ, leftLift_nil]
  have hPr := expand_tensor_some X _ hI1' (expand_tensor_some X _ hφr hI2')
  have hPt := expand_tensor_some X _ hI1' (expand_tensor_some X _ hφt hI2')
  have hkPr : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (.tensor rφ.1
      (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = (forestKeys Cat leg i s (.cons t' rest) tj.2).1.length := by
    simp [plusVarCount, hφrc]
  have hkPt : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (.tensor tφ.1
      (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = (treeKeys Cat leg i s t (j + 1)).1.length := by
    simp [plusVarCount, hφtc]
  have hr : DenEq Dt (leftLift Dt.σ (([] ++ portsWordX Cat ws X (Cat.ports ws (dualItems lt))) ++
        List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) eΔr
      (Dt.keyCodesL _ eΔr α (forestKeys Cat leg i s (.cons t' rest) tj.2).1 pΔr) _ _ :=
    ⟨rfl, rfl, (hIHr _ α).symm⟩
  rw [keys_comp_nil Dt hPr hQr _ hkPr _ α, keys_tensor_nilL Dt hI1' (expand_tensor_some X _ hφr hI2') _ rfl _ α,
    keys_tensor_nilR Dt hφr hI2' _ hφrc _ α, hlr] at hr
  have ht : DenEq Dt (leftLift Dt.σ (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ)
      eΔt (Dt.keyCodesL _ eΔt α (treeKeys Cat leg i s t (j + 1)).1 pΔt) _ _ :=
    ⟨rfl, rfl, (hIHt _ α).symm⟩
  rw [keys_comp_nil Dt hPt hQt _ hkPt _ α, keys_tensor_nilL Dt hI1' (expand_tensor_some X _ hφt hI2') _ rfl _ α,
    keys_tensor_nilR Dt hφt hI2' _ hφtc _ α, hlt] at ht
  have hLout : colW Cat ws X s true ++ (colW Cat ws X s false ++ (List.map X.letterOf
      (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false) ++
        WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false))) ++
      colW Cat ws X s false) ++ colW Cat ws X s false) =
      colW Cat ws X s true ++ (colW Cat ws X s false ++ ((colW Cat ws X s false ++ colW Cat ws X s true) ++
        colW Cat ws X s false) ++ colW Cat ws X s false) := by
    rw [hcw]
  have hcg : Dt.keyCodesL ρ eB α ((forestKeys Cat leg i s (.cons t' rest) tj.2).1 ++ (treeKeys Cat leg i s t (j + 1)).1)
      (armCoords eΔr.arity pΔr (armCoords eΔt.arity pΔt [])) =
      nodeCodes (Expr.arity eΔr) (Dt.keyCodesL (leftLift Dt.σ (([] ++ portsWordX Cat ws X (Cat.ports ws (dualItems lt))) ++
        List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) eΔr α
          (forestKeys Cat leg i s (.cons t' rest) tj.2).1 pΔr)
        (nodeCodes (Expr.arity eΔt) (Dt.keyCodesL (leftLift Dt.σ
          (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) eΔt α
            (treeKeys Cat leg i s t (j + 1)).1 pΔt) noCodes) := by
    rw [keyCodesL_heq Dt ρ hwB rfl heB, keys_tensor_nodeCodes Dt hΔr hB' _ _ hvr ρ α,
      keys_tensor_nilR Dt hΔt hJ _ hvt ρ α]
  have hE := (DenEq.castSource' ρ hLout eB _).trans ((DenEq.of_heq hwB rfl heB).trans
    ((DenEq.congr_codes hcg).trans (DenEq.tensor hr (DenEq.tensor ht
      (DenEq.one_one ρ (Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))))
        (Expr.id []) hwJ rfl rfl) (keyCodesL_of_ge Dt hΔt _ α _) (cutAt_comp _ _ (cutAt_noCodes _)))
      (keyCodesL_of_ge Dt hΔr _ α _) (cutAt_comp _ _ (cutAt_noCodes _)))))
  have hvalC : HEq (Expr.value Dt.dim Dt.mat (Expr.comp
      (Expr.tensor (Expr.id (colW Cat ws X s true)) (Expr.tensor (Expr.tensor eIYr
        (Expr.tensor (u := []) (castTgtF hcw ecup₀) eIYt)) (Expr.id (colW Cat ws X s false))))
      (castSource (by simp) (Expr.tensor
        (Expr.comp (Expr.tensor (Expr.id (colW Cat ws X s true)) eCLr) (castSource hcwr (Expr.tensor ecap₀ eIYr)))
        (Expr.comp (Expr.tensor (Expr.id (colW Cat ws X s true)) eCLt) (castSource hcwt (Expr.tensor ecap₀ eIYt)))))))
      (Expr.value Dt.dim Dt.mat eF) := by
    rw [comp_eq_of_heq (by rw [hcw]) (heq_cupY eIYr eIYt _ _ hcw.symm (heq_castTgtF hcw ecup₀))
      ((heq_castSource _ _).trans (heq_castSource hmid _).symm)]
    exact hvalE
  have hcore := forest_core ρ edup eφr eφt (castTgtF hcw ecup₀) eIYr eIYt _ _ (Expr.id []) eF
    (castSource hLout eB) (Dt.keyCodesL (leftLift Dt.σ (colW Cat ws X s false) ρ) edup α
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]) pdup)
    _ _ _ (keyCodesL_of_ge Dt hφr _ α _) hvIYr hvIYt rfl hσcore hcupR hQtR hQtp rfl hvalC hE
  have hCUPde : DenEq Dt (leftLift Dt.σ (colW Cat ws X s false) ρ)
      (Expr.tensor (Expr.id (colW Cat ws X s false)) (Expr.tensor ecup₀ (Expr.id (colW Cat ws X s false)))) noCodes
      (Expr.tensor (Expr.id (colW Cat ws X s false)) (Expr.tensor (castTgtF hcw ecup₀) (Expr.id (colW Cat ws X s false))))
      noCodes :=
    DenEq.tensor_free _ DenEq.refl' (DenEq.tensor_free _ (DenEq.of_heq rfl hcw (heq_castTgtF hcw ecup₀).symm)
      DenEq.refl')
  have hLD := DenEq.comp (DenEq.tensor (DenEq.refl' (e := Expr.id (S := P.R.signature) (colW Cat ws X s true))
      (c := noCodes)) (DenEq.tensor (DenEq.comp (DenEq.refl' (e := edup)
        (c := Dt.keyCodesL (leftLift Dt.σ (colW Cat ws X s false) ρ) edup α
          (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false]) pdup))
        hCUPde (keyCodesL_of_ge Dt hdupE _ α _) (keyCodesL_of_ge Dt hdupE _ α _))
        (DenEq.refl' (e := Expr.id (S := P.R.signature) (colW Cat ws X s false)) (c := noCodes))
        (cutAt_comp _ _ (cutAt_noCodes _)) (cutAt_comp _ _ (cutAt_noCodes _)))
      (cutAt_noCodes _) (cutAt_noCodes _))
    (DenEq.castSource' ρ hLout eB (Dt.keyCodesL ρ eB α
      ((forestKeys Cat leg i s (.cons t' rest) tj.2).1 ++ (treeKeys Cat leg i s t (j + 1)).1)
      (armCoords eΔr.arity pΔr (armCoords eΔt.arity pΔt [])))).symm
    (cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _))) (cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _)))
  exact ((hLD.trans hcore).symm).2.2

end SymPlGH.Paper.Section14Record
