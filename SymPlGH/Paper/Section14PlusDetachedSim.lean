module

public import SymPlGH.Paper.Section14PlusDetachedHEq
public import SymPlGH.Paper.Section14DiscBitsDetached

/-!
# The step of the simulation at a detached tree (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The expansion writes the map of a detached tree on the wire `m` as
`incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)`, the disc of the tree as the last local tensor
`incl ; (1_{A^∨} ⊗ one ⊗ 1_A) ; ((1_{A^∨} ⊗ cup_A) ; (two ⊗ 1_{A^∨})) ⊗ 1_{A A}` followed by the disc of the tree. The
equality tensor of two legs `two` is natural at every lift and read alike in both (`den_wrapOcc_natural`); the snake
`(1 ⊗ cup) ; (two ⊗ 1)` of the disc has value one; the disc of the tree simulates the bent tree map
`(1 ⊗ φ ⊗ 1) ; (1 ⊗ χ_Y) ; (cap ⊗ 1_Y)` (`TreeSim`); and `two` after the crossing has the value of the cap after it. So the
parts of the detached tree simulate its expansion (`partsSim_detached`, `nodeSimStep_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature)

/-- **The snake of the disc of a detached tree**: the cup of the colour beside the dual colour, then the equality
tensor of two legs `x` beside the dual colour, beside the branch and the loop. -/
def detSnake (s : Bool) (x : CExpr P.R.signature) : CExpr P.R.signature :=
  .tensor (.comp (.tensor (.identity (Cat.colourPort ws s true)) (.cup (Cat.colourPort ws s false)))
      (.tensor x (.identity (Cat.colourPort ws s true))))
    (.tensor (.identity (Cat.colourPort ws s false)) (.identity (Cat.colourPort ws s false)))

/-- **The end of the expansion of a detached tree**: the loop passing the string `Y` from its right, then the equality
tensor of two legs `x` beside the string. -/
def detEnd (s : Bool) (Y : List (ℕ × Bool)) (x : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y)) (.tensor x (Cat.idPorts ws Y))

/-- **The values used at a detached tree**: the snake of the disc has value one, and the end of the expansion has the
value of the free part of the bent tree map. -/
structure DetValues (s : Bool) (x : CExpr P.R.signature) (Y : List (ℕ × Bool)) : Prop where
  snake : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X (Cat.plusProgram ws) (detSnake Cat ws s x) = some (⟨u, v, e⟩, ps) →
      ∃ e' : Expr P.R.signature u u, (⟨u, v, e⟩ : Σ a b, Expr P.R.signature a b) = ⟨u, u, e'⟩ ∧
        Expr.value Dt.dim Dt.mat e' = 1
  cap : ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X (Cat.plusProgram ws) (detEnd Cat ws s Y x) = some (⟨u, v, e⟩, ps) →
      ∃ (v' : List (Fin P.R.letters)) (e' : Expr P.R.signature u v') (ps' : List ℕ),
        CExpr.expandVars X (Cat.plusProgram ws) (bentFree Cat ws s Y) = some (⟨u, v', e'⟩, ps') ∧ v = v' ∧
          HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')

/-- The equality tensor of two legs of the side `s` with its legs at the counter `c`. -/
abbrev detTwo (i c : ℕ) (s : Bool) (k : Fin P.R.signature.coupons) : CExpr P.R.signature :=
  Cat.wrapOcc ws (leg i c) k [Cat.colourLetter s true, Cat.colourLetter s false] []

/-- The condition under which the equality tensor of two legs is read as a free part. -/
abbrev TwoFree (α : PlusVarKey → Option (Fin d)) (key : PlusVarKey) : Prop :=
  α key = none ∨ α key = some (Dt.code 1)

/-- **The equality tensor of two legs read at its key**, at every lift. -/
theorem den_detTwo_cond (s : Bool) (i c : ℕ) (k : Fin P.R.signature.coupons) (hDH : DetHyps Cat ws Dt X s)
    (hk : Cat.eqTwo s = some k) (hleg : ∀ o a, leg i c o a = .identity (Cat.leafAddr ws a, false))
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (detTwo Cat ws leg i c s k) = some (⟨u, v, e⟩, ps))
    (α : PlusVarKey → Option (Fin d)) (l : Dt.H) :
    Dt.den l e (Dt.keyCodesL l e α [.occ i c] ps) =
      if TwoFree Dt α (.occ i c) then Dt.den l e noCodes else 0 :=
  den_wrapOcc_natural Cat ws Dt X hDH.B_unitary _ k _ (leg i c) hleg (hDH.two_natural k hk) hDH.move_one
    hDH.move_inj h (.occ i c) l α

/-- **The snake of the disc read at the key of the equality tensor of two legs.** -/
theorem den_detSnake_cond (s : Bool) (i c : ℕ) (k : Fin P.R.signature.coupons) (hDH : DetHyps Cat ws Dt X s)
    (hk : Cat.eqTwo s = some k) (hleg : ∀ o a, leg i c o a = .identity (Cat.leafAddr ws a, false))
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (detSnake Cat ws s (detTwo Cat ws leg i c s k)) = some (⟨u, v, e⟩, ps))
    (α : PlusVarKey → Option (Fin d)) (ρ : Dt.H) :
    Dt.den ρ e (Dt.keyCodesL ρ e α [.occ i c] ps) =
      if TwoFree Dt α (.occ i c) then Dt.den ρ e noCodes else 0 := by
  have hk2 : plusVarCount (detTwo Cat ws leg i c s k) = [PlusVarKey.occ i c].length := by
    have := plusVarCount_wrapOcc Cat ws i c leg k [Cat.colourLetter s true, Cat.colourLetter s false] []
    rw [this]
    simp [occKeys, legKeysAt, hleg, plusVarCount]
  obtain ⟨z₁, z₂, z₃, z₄, eCC, eAA, pCC, pAA, rfl, rfl, hCC, hAA, heSn, rfl⟩ := cexpand_tensor_inv h
  cases eq_of_heq heSn
  obtain ⟨zc, eCup, eTI, pCup, pTI, hCup, hTI, rfl, rfl⟩ := cexpand_comp_inv hCC
  obtain ⟨t₁, t₂, t₃, t₄, e₂, eIA, p₂, pIA, rfl, rfl, h₂, hIA, heTI, rfl⟩ := cexpand_tensor_inv hTI
  cases eq_of_heq heTI
  have hkCC : plusVarCount (.comp (.tensor (.identity (Cat.colourPort ws s true)) (.cup (Cat.colourPort ws s false)))
      (.tensor (detTwo Cat ws leg i c s k) (.identity (Cat.colourPort ws s true))) : CExpr P.R.signature) =
      [PlusVarKey.occ i c].length := by
    simp only [plusVarCount]; rw [hk2]; rfl
  have hkCup : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (.cup (Cat.colourPort ws s false)) :
      CExpr P.R.signature) = ([] : List PlusVarKey).length := rfl
  -- the codes, node by node
  have cSn := keys_tensor_nodeCodes Dt hCC hAA [.occ i c] [] hkCC ρ α
  simp only [List.append_nil, keyCodesL_nil] at cSn
  rw [cSn]
  refine den_tensor_cond Dt _ _ _ (fun l => Dt.keyCodesL l _ α [.occ i c] _)
    (fun l j hj => keyCodesL_of_ge Dt hCC l α _ j hj) (fun l => ?_) ρ
  have cCC := keys_comp_nodeCodes Dt hCup hTI [] [.occ i c] hkCup l α
  simp only [List.nil_append, keyCodesL_nil] at cCC
  rw [cCC]
  refine den_comp_cond Dt _ _ _ _ l ?_
  have cTI := keys_tensor_nodeCodes Dt h₂ hIA [.occ i c] [] hk2 l α
  simp only [List.append_nil, keyCodesL_nil] at cTI
  rw [cTI]
  exact den_tensor_cond Dt _ _ _ (fun l' => Dt.keyCodesL l' _ α [.occ i c] _)
    (fun l' j hj => keyCodesL_of_ge Dt h₂ l' α _ j hj)
    (fun l' => den_detTwo_cond Cat ws leg Dt X s i c k hDH hk hleg h₂ α l') l

/-- **The end of the expansion read at the key of the equality tensor of two legs.** -/
theorem den_detEnd_cond (s : Bool) (i c : ℕ) (k : Fin P.R.signature.coupons) (Y : List (ℕ × Bool))
    (hDH : DetHyps Cat ws Dt X s)
    (hk : Cat.eqTwo s = some k) (hleg : ∀ o a, leg i c o a = .identity (Cat.leafAddr ws a, false))
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (detEnd Cat ws s Y (detTwo Cat ws leg i c s k)) = some (⟨u, v, e⟩, ps))
    (α : PlusVarKey → Option (Fin d)) (ρ : Dt.H) :
    Dt.den ρ e (Dt.keyCodesL ρ e α [.occ i c] ps) =
      if TwoFree Dt α (.occ i c) then Dt.den ρ e noCodes else 0 := by
  have hk2 : plusVarCount (detTwo Cat ws leg i c s k) = [PlusVarKey.occ i c].length := by
    have := plusVarCount_wrapOcc Cat ws i c leg k [Cat.colourLetter s true, Cat.colourLetter s false] []
    rw [this]
    simp [occKeys, legKeysAt, hleg, plusVarCount]
  obtain ⟨zc, eS₃, eS₄, pS₃, pS₄, hS₃, hS₄, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨t₁, t₂, t₃, t₄, e₂, eIY, p₂, pIY, rfl, rfl, h₂, hIY, heS₄, rfl⟩ := cexpand_tensor_inv hS₄
  cases eq_of_heq heS₄
  have hkS₃ : plusVarCount (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y) :
      CExpr P.R.signature) = ([] : List PlusVarKey).length := by
    simp [plusVarCount, plusVarCount_crossLeft]
  have cE := keys_comp_nodeCodes Dt hS₃ hS₄ [] [.occ i c] hkS₃ ρ α
  simp only [List.nil_append, keyCodesL_nil] at cE
  rw [cE]
  refine den_comp_cond Dt _ _ _ _ ρ ?_
  have cS₄ := keys_tensor_nodeCodes Dt h₂ hIY [.occ i c] [] hk2 ρ α
  simp only [List.append_nil, keyCodesL_nil] at cS₄
  rw [cS₄]
  exact den_tensor_cond Dt _ _ _ (fun l' => Dt.keyCodesL l' _ α [.occ i c] _)
    (fun l' j hj => keyCodesL_of_ge Dt h₂ l' α _ j hj)
    (fun l' => den_detTwo_cond Cat ws leg Dt X s i c k hDH hk hleg h₂ α l') ρ

/-- The codes of a node vanish past its arms. -/
theorem nodeCodes_of_ge {a b : ℕ} {c₁ c₂ : ℕ → Option (Fin d)} (h₁ : ∀ j, a ≤ j → c₁ j = none)
    (h₂ : ∀ j, b ≤ j → c₂ j = none) : ∀ J, 1 + a + b ≤ J → nodeCodes a c₁ c₂ J = none := by
  intro J hJ
  cases J with
  | zero => rfl
  | succ j =>
    simp only [nodeCodes]
    split_ifs
    · omega
    · exact h₂ _ (by omega)

/-- The codes of a node whose second arm carries none vanish past the arity of the tensor of its first arm with an
identity. -/
theorem nodeCodes_noCodes_of_ge {u v w : List (Fin P.R.letters)} (f : Expr P.R.signature u v)
    (c₁ : ℕ → Option (Fin d)) (hc₁ : ∀ j, Expr.arity f ≤ j → c₁ j = none) :
    ∀ j, Expr.arity (Expr.tensor f (Expr.id (S := P.R.signature) w)) ≤ j →
      nodeCodes (Expr.arity f) c₁ (noCodes : ℕ → Option (Fin d)) j = none := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    simp only [nodeCodes]
    split_ifs
    · exact hc₁ j (by simp [Expr.arity] at hj; omega)
    · rfl

/-- **The summed term of a tensor product depends on its second arm only through the summed term of the arm.** -/
theorem den_tensor_congr_right {u v u' v' : List (Fin P.R.letters)} (f : Expr P.R.signature u v)
    (g g' : Expr P.R.signature u' v') (cf cg cg' : ℕ → Option (Fin d)) (ρ : Dt.H) {a : ℕ} (ha : a = Expr.arity f)
    (h : Dt.den ρ g cg = Dt.den ρ g' cg') :
    Dt.den ρ (Expr.tensor f g) (nodeCodes a cf cg) =
      Dt.den ρ (Expr.tensor f g') (nodeCodes a cf cg') := by
  subst ha
  unfold PTData.den at h ⊢
  let _ := Dt.grp
  rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
    partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g' _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, h]

/-- **The map of a detached tree after the equality tensor of one leg, split**: the equality tensor of one leg beside the
dual colour and the loop, then the tree map beside them. -/
theorem den_S2_split (s : Bool) (one φ : CExpr P.R.signature) (kO kt : List PlusVarKey)
    (hkO : plusVarCount one = kO.length) (hkt : plusVarCount φ = kt.length)
    {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor (.comp one φ) (.identity (Cat.colourPort ws s false)))) = some (⟨u, v, e⟩, ps)) :
    ∃ (w : List (Fin P.R.letters)) (e₁ : Expr P.R.signature u w) (e₂ : Expr P.R.signature w v) (p₁ p₂ : List ℕ),
      CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor one (.identity (Cat.colourPort ws s false)))) = some (⟨u, w, e₁⟩, p₁) ∧
      CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor φ (.identity (Cat.colourPort ws s false)))) = some (⟨w, v, e₂⟩, p₂) ∧
      ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
        Dt.den ρ e (Dt.keyCodesL ρ e α (kO ++ kt) ps) =
          Dt.den ρ e₂ (Dt.keyCodesL ρ e₂ α kt p₂) * Dt.den ρ e₁ (Dt.keyCodesL ρ e₁ α kO p₁) := by
  obtain ⟨a₁, b₁, a₂, b₂, eIv, eX, pIv, pX, rfl, rfl, hIv, hX, heX, rfl⟩ := cexpand_tensor_inv h
  cases eq_of_heq heX
  obtain ⟨hIE, rfl⟩ := expand_identity X _ _ hIv
  obtain ⟨rfl, hIE⟩ := Sigma.mk.inj_iff.mp hIE
  obtain ⟨rfl, hIE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hIE)
  cases eq_of_heq hIE
  obtain ⟨c₁, d₁, c₂, d₂, eOP, eIA, pOP, pIA, rfl, rfl, hOP, hIA, heX', rfl⟩ := cexpand_tensor_inv hX
  cases eq_of_heq heX'
  obtain ⟨hAE, rfl⟩ := expand_identity X _ _ hIA
  obtain ⟨rfl, hAE⟩ := Sigma.mk.inj_iff.mp hAE
  obtain ⟨rfl, hAE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hAE)
  cases eq_of_heq hAE
  obtain ⟨wm, eOne, eφ, pOne, pφ, hOne, hφ, rfl, rfl⟩ := cexpand_comp_inv hOP
  have hId : ∀ q : ℕ × Bool, CExpr.expandVars X (Cat.plusProgram ws) (.identity q) =
      some (⟨_, _, Expr.id ((portWordAt (Cat.plusProgram ws) q).map X.letterOf)⟩, []) := fun q => rfl
  have h₁ : CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor one (.identity (Cat.colourPort ws s false)))) =
      some (⟨_, _, Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf))
        (Expr.tensor eOne (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)))⟩,
        armCoords 1 [] (armCoords (Expr.arity eOne) pOne [])) := by
    rw [CExpr.expandVars, hId, CExpr.expandVars, hOne, hId]
    rfl
  have hX₁ : CExpr.expandVars X (Cat.plusProgram ws)
      (.tensor one (.identity (Cat.colourPort ws s false)) : CExpr P.R.signature) =
      some (⟨_, _, Expr.tensor eOne (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map
        X.letterOf))⟩, armCoords (Expr.arity eOne) pOne []) := by
    rw [CExpr.expandVars, hOne, hId]
    rfl
  have h₂ : CExpr.expandVars X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false)))) =
      some (⟨_, _, Expr.tensor (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s true)).map X.letterOf))
        (Expr.tensor eφ (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf)))⟩,
        armCoords 1 [] (armCoords (Expr.arity eφ) pφ [])) := by
    rw [CExpr.expandVars, hId, CExpr.expandVars, hφ, hId]
    rfl
  have hX₂ : CExpr.expandVars X (Cat.plusProgram ws)
      (.tensor φ (.identity (Cat.colourPort ws s false)) : CExpr P.R.signature) =
      some (⟨_, _, Expr.tensor eφ (Expr.id ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map
        X.letterOf))⟩, armCoords (Expr.arity eφ) pφ []) := by
    rw [CExpr.expandVars, hφ, hId]
    rfl
  refine ⟨_, _, _, _, _, h₁, h₂, fun ρ α => ?_⟩
  have ha1 : ∀ w : List (Fin P.R.letters), Expr.arity (Expr.id (S := P.R.signature) w) = 1 := fun _ => rfl
  have hkOP : plusVarCount (CExpr.comp one φ) = (kO ++ kt).length := by
    simp [plusVarCount, hkO, hkt]
  set lA := @leftLift _ Dt.H Dt.grp Dt.σ ((portWordAt (Cat.plusProgram ws) (Cat.colourPort ws s false)).map X.letterOf) ρ
    with hlA
  -- the codes of the three expressions as codes of nodes
  have c₀ := keys_tensor_nodeCodes Dt hIv hX [] (kO ++ kt) rfl ρ α
  have c₀' := keys_tensor_nodeCodes Dt hOP hIA (kO ++ kt) [] hkOP ρ α
  have c₀'' := keys_comp_nodeCodes Dt hOne hφ kO kt hkO lA α
  have c₁ := keys_tensor_nodeCodes Dt (hId (Cat.colourPort ws s true)) hX₁ [] kO rfl ρ α
  have c₁' := keys_tensor_nodeCodes Dt hOne (hId (Cat.colourPort ws s false)) kO [] hkO ρ α
  have c₂ := keys_tensor_nodeCodes Dt (hId (Cat.colourPort ws s true)) hX₂ [] kt rfl ρ α
  have c₂' := keys_tensor_nodeCodes Dt hφ (hId (Cat.colourPort ws s false)) kt [] hkt ρ α
  simp only [List.nil_append, List.append_nil, keyCodesL_nil] at c₀ c₀' c₁ c₁' c₂ c₂'
  rw [ha1] at c₁ c₂
  rw [c₀, c₀', c₀'', c₁, c₁', c₂, c₂']
  simp only [ha1]
  -- the interchange beside the loop, then beside the dual colour
  rw [den_tensor_congr_right Dt _ _ _ noCodes _ _ ρ (a := 1) rfl (by
    unfold PTData.den
    let _ := Dt.grp
    exact partDen_tensor_comp_id Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
      Dt.readers_complete ρ eOne eφ _ _)]
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_id_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
      Dt.readers_complete ρ _ _ _ _,
    partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ _ _ _ rfl,
    cArmL_nodeCodes _ rfl, cArmR_nodeCodes _ rfl]
  congr 1
  congr 1
  funext J
  unfold cutCodes
  split_ifs with hJ
  · rfl
  · refine (nodeCodes_of_ge (b := 1 + Expr.arity eOne + 1) (fun _ _ => rfl)
      (nodeCodes_of_ge (b := 1) (keyCodesL_of_ge Dt hOne lA α kO) (fun _ _ => rfl)) J ?_).symm
    simp only [Expr.arity] at hJ
    omega

/-- **The core of the step at a detached tree**: where the disc `Δ` of the tree simulates its bent map, the disc of the
detached tree simulates its expansion. -/
theorem denSim_detached_core (s : Bool) (i c : ℕ) (m : Letter) (incl one φ : CExpr P.R.signature)
    (k : Fin P.R.signature.coupons) (Y : List (ℕ × Bool)) (Δ : Disc Letter (Section14Composite.Piece P))
    (kI kO kt : List PlusVarKey) (hDH : DetHyps Cat ws Dt X s) (hk : Cat.eqTwo s = some k)
    (hleg : ∀ o a, leg i c o a = .identity (Cat.leafAddr ws a, false))
    (hkI : plusVarCount incl = kI.length) (hkO : plusVarCount one = kO.length) (hkt : plusVarCount φ = kt.length)
    (hkΔ : plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) = kt.length)
    (hV : DetValues Cat ws Dt X s (detTwo Cat ws leg i c s k) Y)
    (htree : DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s Y φ) kt (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ))
      kt) :
    DenSim Dt X (Cat.plusProgram ws)
      (.comp incl (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor (.comp one φ) (.identity (Cat.colourPort ws s false)))) (detEnd Cat ws s Y (detTwo Cat ws leg i c s k))))
      (kI ++ (kO ++ (kt ++ [.occ i c])))
      (flatten Cat ws (Disc.term (plusKinds Cat ws) (.local (Cat.wl m)
        (some (.atom (topPiece Cat ws s (Cat.wl m) incl one (detTwo Cat ws leg i c s k)))) (.disc Δ .nil))))
      (kI ++ (kO ++ ([.occ i c] ++ kt))) := by
  intro uT vT uD vD eT eD psT psD hT hD
  set two := detTwo Cat ws leg i c s k with htwo
  have hDf : flatten Cat ws (Disc.term (plusKinds Cat ws) (.local (Cat.wl m)
      (some (.atom (topPiece Cat ws s (Cat.wl m) incl one two))) (.disc Δ .nil))) =
      .comp (.comp incl (.comp (.tensor (.identity (Cat.colourPort ws s true))
        (.tensor one (.identity (Cat.colourPort ws s false)))) (detSnake Cat ws s two)))
        (.tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) (.identity (Cat.emptyAddr ws, false))) := rfl
  rw [hDf] at hD
  have hk2 : plusVarCount two = [PlusVarKey.occ i c].length := by
    have := plusVarCount_wrapOcc Cat ws i c leg k [Cat.colourLetter s true, Cat.colourLetter s false] []
    rw [this]
    simp [occKeys, legKeysAt, hleg, plusVarCount]
  have hkS2' : plusVarCount (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor one (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = kO.length := by
    simp [plusVarCount, hkO]
  have hkSn : plusVarCount (detSnake Cat ws s two) = [PlusVarKey.occ i c].length := by
    simp only [detSnake, plusVarCount]
    rw [hk2]
    rfl
  -- D, arm by arm
  obtain ⟨vR, eTOP, eTL, pTOP, pTL, hTOP, hTL, rfl, rfl, hdD⟩ :=
    den_comp_keys Dt hD (kI ++ (kO ++ [.occ i c])) kt (by simp [plusVarCount, hkI, hkO, hkSn])
  obtain ⟨vI, eI, eR₂, pI, pR₂, hI, hR₂, rfl, rfl, hdTOP⟩ := den_comp_keys Dt hTOP kI (kO ++ [.occ i c]) hkI
  obtain ⟨vS, eS₂, eSn, pS₂, pSn, hS₂, hSn, rfl, rfl, hdR₂⟩ := den_comp_keys Dt hR₂ kO [.occ i c] hkS2'
  obtain ⟨eSn', hSnE, hSnv⟩ := hV.snake vS vR eSn pSn hSn
  obtain ⟨-, hSnE⟩ := Sigma.mk.inj_iff.mp hSnE
  obtain ⟨rfl, hSnE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hSnE)
  cases eq_of_heq hSnE
  obtain ⟨y₁, y₂, y₃, y₄, eDT, eE, pDT, pE, rfl, rfl, hDT, hE, heTL, rfl⟩ := cexpand_tensor_inv hTL
  obtain ⟨hEE, rfl⟩ := expand_identity X _ _ hE
  obtain ⟨rfl, hEE⟩ := Sigma.mk.inj_iff.mp hEE
  obtain ⟨rfl, hEE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hEE)
  cases eq_of_heq hEE
  cases eq_of_heq heTL
  have hy : List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)) = [] := by
    simp [portWordAt, Cat.word_emptyAddr ws]
  -- T, arm by arm, its parts being those of D
  obtain ⟨vA, eI', eRT, pI', pRT, hI', hRT, rfl, rfl, hdT⟩ :=
    den_comp_keys Dt hT kI (kO ++ (kt ++ [.occ i c])) hkI
  rw [hI] at hI'
  simp only [Option.some.injEq, Prod.mk.injEq] at hI'
  obtain ⟨hIE, rfl⟩ := hI'
  obtain ⟨rfl, hIE⟩ := Sigma.mk.inj_iff.mp hIE
  obtain ⟨rfl, hIE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hIE)
  cases eq_of_heq hIE
  have hkS2 : plusVarCount (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor (.comp one φ) (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = (kO ++ kt).length := by
    simp [plusVarCount, hkO, hkt]
  rw [show kO ++ (kt ++ [PlusVarKey.occ i c]) = (kO ++ kt) ++ [.occ i c] from (List.append_assoc _ _ _).symm] at hdT
  obtain ⟨vB, eS₂T, eEnd, pS₂T, pEnd, hS₂T, hEnd, rfl, rfl, hdRT⟩ := den_comp_keys Dt hRT (kO ++ kt) [.occ i c] hkS2
  obtain ⟨w, e₁, e₂, p₁, p₂, h₁, h₂, hsplit⟩ := den_S2_split Cat ws Dt X s one φ kO kt hkO hkt hS₂T
  rw [hS₂] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨h₁E, rfl⟩ := h₁
  obtain ⟨-, h₁E⟩ := Sigma.mk.inj_iff.mp h₁E
  obtain ⟨rfl, h₁E⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₁E)
  cases eq_of_heq h₁E
  obtain ⟨v', eBF, pBF, hBF, rfl, hval⟩ := hV.cap vB vT eEnd pEnd hEnd
  -- the bent tree map, from the parts of the expansion
  have hbent : CExpr.expandVars X (Cat.plusProgram ws) (bentE Cat ws s Y φ) =
      some (⟨_, _, Expr.comp e₂ eBF⟩, armCoords (Expr.arity e₂) p₂ pBF) := by
    rw [show bentE Cat ws s Y φ = .comp (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false)))) (bentFree Cat ws s Y) from rfl, CExpr.expandVars, h₂, hBF]
    simp [armCoords, castSource]
  obtain ⟨hwu, rfl, htr⟩ := htree _ _ _ _ _ eDT _ pDT hbent hDT
  refine ⟨rfl, by rw [hy, List.append_nil], fun ρ α => ?_⟩
  have hkB : plusVarCount (.tensor (.identity (Cat.colourPort ws s true))
      (.tensor φ (.identity (Cat.colourPort ws s false))) : CExpr P.R.signature) = kt.length := by
    simp [plusVarCount, hkt]
  have eT₁ := hdT ρ α
  have eT₂ := hdRT ρ α
  have eD₁ := hdD ρ α
  have eD₂ := hdTOP ρ α
  have eD₃ := hdR₂ ρ α
  simp only [List.append_assoc] at eT₁ eT₂ eD₁ eD₂ eD₃
  rw [eT₁, eT₂, hsplit ρ α, eD₁, eD₂, eD₃,
    den_detEnd_cond Cat ws leg Dt X s i c k Y hDH hk hleg hEnd α ρ,
    den_detSnake_cond Cat ws leg Dt X s i c k hDH hk hleg hSn α ρ]
  -- the tree beside the empty word
  have hE₀ : CExpr.expandVars X (Cat.plusProgram ws) (.identity (Cat.emptyAddr ws, false)) =
      some (⟨_, _, Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)))⟩, []) := rfl
  have cTL := keys_tensor_nodeCodes Dt hDT hE₀ kt [] hkΔ ρ α
  simp only [List.append_nil, keyCodesL_nil] at cTL
  rw [cTL]
  have hTLd : HEq (Dt.den ρ (Expr.tensor eDT (Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws)
      (Cat.emptyAddr ws, false))))) (nodeCodes (Expr.arity eDT) (Dt.keyCodesL (@leftLift _ Dt.H Dt.grp Dt.σ
        (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) eDT α kt pDT) noCodes))
      (Dt.den ρ eDT (Dt.keyCodesL ρ eDT α kt pDT)) := by
    have h := heq_den_tensor_nil Dt ρ eDT
      (Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)))) hy rfl
      (nodeCodes (Expr.arity eDT) (Dt.keyCodesL (@leftLift _ Dt.H Dt.grp Dt.σ
        (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ) eDT α kt pDT) noCodes) rfl
      (fun j => by rw [cArmR_nodeCodes eDT rfl]; rfl)
    rw [cArmL_nodeCodes eDT rfl] at h
    have hl : @leftLift _ Dt.H Dt.grp Dt.σ
        (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ = ρ := by
      rw [hy]; exact @leftLift_nil _ Dt.H Dt.grp Dt.σ ρ
    rw [hl] at h ⊢
    refine h.trans (heq_of_eq ?_)
    congr 1
    funext j
    unfold cutCodes
    split_ifs with hj
    · rfl
    · exact (keyCodesL_of_ge Dt hDT ρ α kt j (not_lt.mp hj)).symm
  have hbentd := den_comp_of_expand Dt h₂ hBF kt [] hkB ρ α
  simp only [List.append_nil, keyCodesL_nil] at hbentd
  have htr' := htr ρ α
  rw [hbentd] at htr'
  by_cases hC : TwoFree Dt α (.occ i c)
  · rw [if_pos hC, if_pos hC, den_one_of_value Dt _ hSnv ρ, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    refine heq_mul_detWords Dt.dim (by rw [hy, List.append_nil]) rfl rfl (heq_mul_detWords Dt.dim
      (by rw [hy, List.append_nil]) rfl rfl ?_ HEq.rfl) HEq.rfl
    refine HEq.trans ?_ (HEq.trans htr' hTLd.symm)
    exact heq_mul_detWords Dt.dim rfl rfl rfl (heq_den_free Dt ρ eEnd eBF rfl rfl hval) HEq.rfl
  · rw [if_neg hC, if_neg hC, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
    exact heq_zero_words Dt.dim (by rw [hy, List.append_nil]) rfl

/-- **A simulated expression beside the identity of the empty word** is simulated by the same expression. -/
theorem denSim_tensor_empty {cT cD : CExpr P.R.signature} {kT kD : List PlusVarKey}
    (hk : plusVarCount cD = kD.length) (h : DenSim Dt X (Cat.plusProgram ws) cT kT cD kD) :
    DenSim Dt X (Cat.plusProgram ws) cT kT (.tensor cD (.identity (Cat.emptyAddr ws, false))) kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨y₁, y₂, y₃, y₄, eD', eE, pD', pE, rfl, rfl, hD', hE, heD, rfl⟩ := cexpand_tensor_inv hD
  obtain ⟨hEE, rfl⟩ := expand_identity X _ _ hE
  obtain ⟨rfl, hEE⟩ := Sigma.mk.inj_iff.mp hEE
  obtain ⟨rfl, hEE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hEE)
  cases eq_of_heq hEE
  cases eq_of_heq heD
  have hy : List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)) = [] := by
    simp [portWordAt, Cat.word_emptyAddr ws]
  obtain ⟨rfl, rfl, hden⟩ := h _ _ _ _ eT eD' psT pD' hT hD'
  refine ⟨by rw [hy, List.append_nil], by rw [hy, List.append_nil], fun ρ α => ?_⟩
  have hE₀ : CExpr.expandVars X (Cat.plusProgram ws) (.identity (Cat.emptyAddr ws, false)) =
      some (⟨_, _, Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)))⟩, []) := rfl
  have cT := keys_tensor_nodeCodes Dt hD' hE₀ kD [] hk ρ α
  simp only [List.append_nil, keyCodesL_nil] at cT
  rw [cT]
  have hl : @leftLift _ Dt.H Dt.grp Dt.σ
      (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false))) ρ = ρ := by
    rw [hy]; exact @leftLift_nil _ Dt.H Dt.grp Dt.σ ρ
  rw [hl]
  refine (hden ρ α).trans ?_
  have h2 := heq_den_tensor_nil Dt ρ eD'
    (Expr.id (List.map X.letterOf (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)))) hy rfl
    (nodeCodes (Expr.arity eD') (Dt.keyCodesL ρ eD' α kD pD') noCodes) rfl
    (fun j => by rw [cArmR_nodeCodes eD' rfl]; rfl)
  rw [cArmL_nodeCodes eD' rfl] at h2
  refine HEq.trans (heq_of_eq ?_) h2.symm
  congr 1
  funext j
  unfold cutCodes
  split_ifs with hj
  · rfl
  · exact keyCodesL_of_ge Dt hD' ρ α kD j (not_lt.mp hj)

/-- **Simulation on a set of valuations from simulation at every valuation**, where the set imposes nothing on the keys
of the second expression. -/
theorem ptSim_of_denSim {A : Set (PlusVarKey → Option (Fin d))} {cT cD : CExpr P.R.signature}
    {kT kD : List PlusVarKey} (hA : ∀ α : PlusVarKey → Option (Fin d), ∃ α' ∈ A, ∀ key ∈ kD, α' key = α key)
    (h : DenSim Dt X (Cat.plusProgram ws) cT kT cD kD) : PTSim Dt X (Cat.plusProgram ws) A cT kT cD kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨hu, hv, hden⟩ := h uT vT uD vD eT eD psT psD hT hD
  exact ⟨hu, hv, fun ρ α _ => hden ρ α, fun ρ α _ => hA α⟩

/-! ## The parts of a detached tree -/

variable (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ)

/-- **The parts of a detached tree simulate its expansion** (Lemma 14.36 at a detached tree): from the facts of the
data at its side, the simulation of the bent map of the tree by its disc, identity colour legs of its equality tensor
of two legs, the values of its snake and its end, the count of the variables of the disc of the tree, and a set of
valuations imposing nothing on its keys. -/
theorem partsSim_detached (t : RTree) (w : ℕ) (env : ℕ → Option (CExpr P.R.signature)) (penv : ℕ → NodeParts P)
    (envK : ℕ → List PlusVarKey) (envKP : ℕ → KeyParts) {A : Set (PlusVarKey → Option (Fin d))}
    (hDH : ∀ s, DetHyps Cat ws Dt X s)
    (htree : ∀ s, TreeSim Cat ws leg Dt X i s t 2)
    (hnb : t.NodesBelow ws.length)
    (hsp : ∀ m, (K.detached t ws w).src = [m] → RTree.SpellsV Cat ws (Cat.side m) t)
    (hleg : ∀ m, (K.detached t ws w).src = [m] → ∀ o a,
      leg i (treeKeys Cat leg i (Cat.side m) t 2).2 o a = .identity (Cat.leafAddr ws a, false))
    (hV : ∀ m k l, (K.detached t ws w).src = [m] → Cat.eqTwo (Cat.side m) = some k → t.items = some l →
      DetValues Cat ws Dt X (Cat.side m) (detTwo Cat ws leg i (treeKeys Cat leg i (Cat.side m) t 2).2 (Cat.side m) k)
        (Cat.ports ws (dualItems l)))
    (hkΔ : ∀ s G' (Δ : Disc Letter (Section14Composite.Piece P)) j', detTree Cat ws leg i s t 2 G' = some (Δ, j') →
      plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) = (treeKeys Cat leg i s t 2).1.length)
    (hA : ∀ α : PlusVarKey → Option (Fin d), ∃ α' ∈ A,
      ∀ key ∈ (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc, α' key = α key) :
    PartsSim Cat ws Dt X A (Cat.nodePlus ws leg K legs env i (.detached t w))
      (nodeTextKeys Cat ws leg K rotT envK i (.detached t w)) (nodeParts Cat ws leg K legs G penv i (.detached t w))
      (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)) := by
  -- the pieces of the expansion and of the disc, and their keys
  have key : ∀ (m : Letter) (x : CExpr P.R.signature) (Δ : Disc Letter (Section14Composite.Piece P)),
      (K.detached t ws w).src = [m] →
      Cat.nodePlus ws leg K legs env i (.detached t w) = some x →
      detachedDisc Cat ws leg i m t G = some Δ →
        DenSim Dt X (Cat.plusProgram ws) x (nodeTextKeys Cat ws leg K rotT envK i (.detached t w))
          (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ))
          (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc ∧
        plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) =
          (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc.length := by
    intro m x Δ hm hx hΔ
    simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨incl, hincl, one, hone, ⟨φ, c⟩, htm, two, htwo, l, hl, rfl⟩ := hx
    simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
    obtain ⟨incl', hincl', one', hone', ⟨Δt, c'⟩, hdt, two', htwo', rfl⟩ := hΔ
    rw [hincl] at hincl'
    cases hincl'
    rw [hone] at hone'
    cases hone'
    obtain ⟨⟨φ', hφ'⟩, -⟩ := detTree_old Cat ws leg leg i (Cat.side m) t 2 G Δt c' hdt
    rw [htm] at hφ'
    simp only [Option.some.injEq, Prod.mk.injEq] at hφ'
    obtain ⟨rfl, rfl⟩ := hφ'
    rw [htwo] at htwo'
    cases htwo'
    obtain ⟨hφk, hc⟩ := plusVarCount_treeMap Cat ws leg i (Cat.side m) t 2 htm
    subst hc
    unfold PlusCatalogue.occAt at htwo
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp htwo
    have hkI := plusVarCount_occAt Cat ws hincl
    have hkO := plusVarCount_occAt Cat ws hone
    have hk2 : occKeys leg i (treeKeys Cat leg i (Cat.side m) t 2).2
        [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [] =
        [PlusVarKey.occ i (treeKeys Cat leg i (Cat.side m) t 2).2] := by
      simp [occKeys, legKeysAt, hleg m hm, plusVarCount]
    have hT : nodeTextKeys Cat ws leg K rotT envK i (.detached t w) =
        occKeys leg i 0 (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] ++
          (occKeys leg i 1 [] [Cat.colourLetter (Cat.side m) false] ++ ((treeKeys Cat leg i (Cat.side m) t 2).1 ++
            [PlusVarKey.occ i (treeKeys Cat leg i (Cat.side m) t 2).2])) := by
      simp only [nodeTextKeys, hm, detTopKeys, hk2, List.append_assoc]
    have hD : (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc =
        occKeys leg i 0 (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] ++
          (occKeys leg i 1 [] [Cat.colourLetter (Cat.side m) false] ++
            ([PlusVarKey.occ i (treeKeys Cat leg i (Cat.side m) t 2).2] ++ (treeKeys Cat leg i (Cat.side m) t 2).1)) := by
      simp only [nodeDiscKeys, hm, detTopKeys, hk2, KeyParts.ofDisc, List.append_assoc]
    rw [hT, hD]
    have hΔk := hkΔ (Cat.side m) G Δt _ hdt
    refine ⟨denSim_detached_core Cat ws leg Dt X (Cat.side m) i _ m incl one φ k (Cat.ports ws (dualItems l)) Δt
      _ _ _ (hDH _) hk (hleg m hm) hkI hkO hφk hΔk (hV m k l hm hk hl)
      (htree _ G Δt _ φ _ l hdt htm hl hnb (hsp m hm)), ?_⟩
    have hk2' : plusVarCount (detTwo Cat ws leg i (treeKeys Cat leg i (Cat.side m) t 2).2 (Cat.side m) k) =
        [PlusVarKey.occ i (treeKeys Cat leg i (Cat.side m) t 2).2].length := by
      rw [plusVarCount_wrapOcc, hk2]
    show plusVarCount incl + (plusVarCount (.tensor (.identity (Cat.colourPort ws (Cat.side m) true))
      (.tensor one (.identity (Cat.colourPort ws (Cat.side m) false))) : CExpr P.R.signature) +
      plusVarCount (detSnake Cat ws (Cat.side m) (detTwo Cat ws leg i (treeKeys Cat leg i (Cat.side m) t 2).2
        (Cat.side m) k))) + (plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δt)) + 0) = _
    simp only [detSnake, plusVarCount, hk2', hkI, hkO, hΔk, List.length_append, List.length_singleton]
    omega
  refine ⟨fun x Δ hx hΔ => ?_, fun x b hx hb => ?_, fun x tt hx ht => ?_⟩
  · rcases hsrc : (K.detached t ws w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
    · simp [PlusCatalogue.nodePlus, hsrc] at hx
    · simp only [nodeParts, hsrc] at hΔ
      split at hΔ
      · rename_i Δ' hΔ'
        simp only [discParts, Option.some.injEq] at hΔ
        subst hΔ
        exact ptSim_of_denSim Cat ws Dt X hA (key m x Δ' hsrc hx hΔ').1
      · simp at hΔ
    · simp [PlusCatalogue.nodePlus, hsrc] at hx
  · rcases hsrc : (K.detached t ws w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
    · simp [PlusCatalogue.nodePlus, hsrc] at hx
    · simp only [nodeParts, hsrc] at hb
      split at hb
      · rename_i Δ' hΔ'
        simp only [discParts, Option.some.injEq] at hb
        subst hb
        have h := key m x Δ' hsrc hx hΔ'
        have hb' : (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).body =
            (nodeDiscKeys Cat ws leg K legs rotD penv envKP i (.detached t w)).disc := by
          simp [nodeDiscKeys, hsrc, KeyParts.ofDisc]
        rw [hb']
        exact ptSim_of_denSim Cat ws Dt X hA (denSim_tensor_empty Cat ws Dt X h.2 h.1)
      · simp at hb
    · simp [PlusCatalogue.nodePlus, hsrc] at hx
  · rcases hsrc : (K.detached t ws w).src with _ | ⟨m, _ | ⟨m', rest⟩⟩
    · simp [PlusCatalogue.nodePlus, hsrc] at hx
    · simp only [nodeParts, hsrc] at ht
      split at ht
      · simp [discParts] at ht
      · simp at ht
    · simp [PlusCatalogue.nodePlus, hsrc] at hx

/-! ## The legs at the node only -/

section Congr

variable {legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem occAt_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ)
    (k : Option (Fin P.R.signature.coupons)) (u v : Word) :
    Cat.occAt ws legT i j k u v = Cat.occAt ws legD i j k u v := by
  have : legT i j = legD i j := funext fun o => funext fun a => h j o a
  simp only [PlusCatalogue.occAt, this]

theorem readoutMap_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) (k : ℕ) :
    ∀ (dd p j : ℕ), Cat.readoutMap ws legT i s k dd p j = Cat.readoutMap ws legD i s k dd p j
  | 0, p, j => by
      simp only [PlusCatalogue.readoutMap, PlusCatalogue.occSelAt]
      exact occAt_congr_leg Cat ws i h j _ _ _
  | dd + 1, p, j => by
      simp only [PlusCatalogue.readoutMap, readoutMap_congr_leg h s k dd]

mutual
theorem treeMap_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), Cat.treeMap ws legT i s t j = Cat.treeMap ws legD i s t j
  | .equality cs, j => by
      simp only [PlusCatalogue.treeMap]
      exact forestMap_congr_leg h s cs j
  | .crossing _ p inv c, j => by
      simp only [PlusCatalogue.treeMap, treeMap_congr_leg h s c j]
  | .readout _ k p dd, j => by
      simp only [PlusCatalogue.treeMap, readoutMap_congr_leg Cat ws i h s k dd p j]
  | .corner _, j => by simp only [PlusCatalogue.treeMap]

theorem forestMap_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), Cat.forestMap ws legT i s cs j = Cat.forestMap ws legD i s cs j
  | .nil, j => by simp only [PlusCatalogue.forestMap]
  | .cons t .nil, j => by
      simp only [PlusCatalogue.forestMap]
      exact treeMap_congr_leg h s t j
  | .cons t (.cons t' rest), j => by
      simp only [PlusCatalogue.forestMap, occAt_congr_leg Cat ws i h, treeMap_congr_leg h s t,
        forestMap_congr_leg h s (.cons t' rest)]
end

theorem legKeysAt_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ) :
    ∀ (offset : ℕ) (w : Word), legKeysAt legT i j offset w = legKeysAt legD i j offset w
  | _, [] => rfl
  | offset, a :: rest => by
      simp only [legKeysAt, h j offset a, legKeysAt_congr_leg h j (offset + 1) rest]

theorem occKeys_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (j : ℕ) (u v : Word) :
    occKeys legT i j u v = occKeys legD i j u v := by
  simp only [occKeys, legKeysAt_congr_leg i h]

mutual
theorem treeKeys_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (t : RTree) (j : ℕ), treeKeys Cat legT i s t j = treeKeys Cat legD i s t j
  | .equality cs, j => by
      simp only [treeKeys]
      exact forestKeys_congr_leg h s cs j
  | .crossing _ _ _ c, j => by
      simp only [treeKeys]
      exact treeKeys_congr_leg h s c j
  | .readout _ k _ dd, j => by simp only [treeKeys, occKeys_congr_leg i h]
  | .corner _, j => by simp only [treeKeys]

theorem forestKeys_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ), forestKeys Cat legT i s cs j = forestKeys Cat legD i s cs j
  | .nil, j => by simp only [forestKeys]
  | .cons t .nil, j => by
      simp only [forestKeys]
      exact treeKeys_congr_leg h s t j
  | .cons t (.cons t' rest), j => by
      simp only [forestKeys, occKeys_congr_leg i h, treeKeys_congr_leg h s t,
        forestKeys_congr_leg h s (.cons t' rest)]
end

theorem nodePlus_detached_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (t : RTree) (w : ℕ)
    (env : ℕ → Option (CExpr P.R.signature)) :
    Cat.nodePlus ws legT K legs env i (.detached t w) = Cat.nodePlus ws legD K legs env i (.detached t w) := by
  simp only [PlusCatalogue.nodePlus, occAt_congr_leg Cat ws i h, treeMap_congr_leg Cat ws i h]

theorem nodeTextKeys_detached_congr_leg (h : ∀ j o a, legT i j o a = legD i j o a) (t : RTree) (w : ℕ)
    (envK : ℕ → List PlusVarKey) :
    nodeTextKeys Cat ws legT K rotT envK i (.detached t w) = nodeTextKeys Cat ws legD K rotT envK i (.detached t w) := by
  simp only [nodeTextKeys, detTopKeys, occKeys_congr_leg i h, treeKeys_congr_leg Cat i h]

end Congr

/-- **The step of the induction at a detached tree** (Lemma 14.36, with Lemma 14.43, 'Trees'). -/
theorem nodeSimStep_detached (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (t : RTree) (w : ℕ)
    {A : Set (PlusVarKey → Option (Fin d))}
    (hDH : ∀ s, DetHyps Cat ws Dt X s)
    (htree : ∀ s, TreeSim Cat ws legD Dt X i s t 2)
    (hnb : t.NodesBelow ws.length)
    (hsp : ∀ m, (K.detached t ws w).src = [m] → RTree.SpellsV Cat ws (Cat.side m) t)
    (hleg : ∀ m, (K.detached t ws w).src = [m] → ∀ o a,
      legD i (treeKeys Cat legD i (Cat.side m) t 2).2 o a = .identity (Cat.leafAddr ws a, false))
    (hV : ∀ m k l, (K.detached t ws w).src = [m] → Cat.eqTwo (Cat.side m) = some k → t.items = some l →
      DetValues Cat ws Dt X (Cat.side m) (detTwo Cat ws legD i (treeKeys Cat legD i (Cat.side m) t 2).2 (Cat.side m) k)
        (Cat.ports ws (dualItems l)))
    (hkΔ : ∀ s G' (Δ : Disc Letter (Section14Composite.Piece P)) j', detTree Cat ws legD i s t 2 G' = some (Δ, j') →
      plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) = (treeKeys Cat legD i s t 2).1.length)
    (hA : ∀ (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts) (α : PlusVarKey → Option (Fin d)), ∃ α' ∈ A,
      ∀ key ∈ (nodeDiscKeys Cat ws legD K legs rotD penv envKP i (.detached t w)).disc, α' key = α key) :
    NodeSimStep Cat ws Dt X A legT legD K legs G rotT rotD i (.detached t w) := by
  intro hlegs env penv envK envKP _
  have hl := hlegs (fun tR tL j k h => by cases h)
  rw [nodePlus_detached_congr_leg Cat ws K legs i hl, nodeTextKeys_detached_congr_leg Cat ws K rotT i hl]
  exact partsSim_detached Cat ws legD Dt X K legs G rotT rotD i t w env penv envK envKP hDH htree hnb hsp hleg hV hkΔ
    (hA penv envKP)

end SymPlGH.Paper.Section14Record
