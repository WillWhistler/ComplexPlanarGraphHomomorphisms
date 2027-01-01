module

public import SymPlGH.Paper.Section14PlusLightNodeSimLaws

/-!
# Identities, regroupings and the construction (C1) in the simulation (Lemma 14.36, with Lemma 14.43)

The maps without variables of value one (`ValueOne`): the identities of ports (`valueOne_idPorts`), composites and
tensor products of them, and the flattened composites of the parts with no local tensor (`valueOne_flatten`). Two such
maps between the same words agree (`freeOK_of_valueOne`). Rewritings of the second expression of a simulation with
the same summed terms (`DenTo`): a composite with a map of value one after it, an identity of the empty word before a
tensor product, the associativity of tensor products, and the juxtaposition of two constructions (C1)
(`denTo_body_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.RecordDatum

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

section Generic

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- No coordinates of variables, no codes. -/
theorem keyCodesL_nilCoords (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (α : PlusVarKey → Option (Fin d))
    (ks : List PlusVarKey) : Dt.keyCodesL ρ e α ks [] = noCodes := by
  funext j
  rw [keyCodesL_eq, coordKey_of_not (fun m h => by simp at h)]
  rfl

theorem valueOne_identity (q : ℕ × Bool) : ValueOne Dt X ws (.identity q) := by
  refine ⟨rfl, fun u v e ps h => ?_⟩
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hE, rfl⟩ := h
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp hE
  obtain ⟨rfl, hE⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hE)
  obtain rfl := eq_of_heq hE
  exact ⟨rfl, HEq.rfl⟩

theorem valueOne_comp {f g : CExpr S} (hf : ValueOne Dt X ws f) (hg : ValueOne Dt X ws g) :
    ValueOne Dt X ws (.comp f g) := by
  refine ⟨by simp [plusVarCount, hf.1, hg.1], fun u w e ps h => ?_⟩
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl⟩ := cexpand_comp_inv h
  obtain ⟨rfl, h1⟩ := hf.2 _ _ ef pf hef
  obtain ⟨rfl, h2⟩ := hg.2 _ _ eg pg heg
  refine ⟨rfl, heq_of_eq ?_⟩
  show Expr.value Dt.dim Dt.mat eg * Expr.value Dt.dim Dt.mat ef = 1
  rw [eq_of_heq h1, eq_of_heq h2, Matrix.one_mul]

theorem valueOne_tensor {f g : CExpr S} (hf : ValueOne Dt X ws f) (hg : ValueOne Dt X ws g) :
    ValueOne Dt X ws (.tensor f g) := by
  refine ⟨by simp [plusVarCount, hf.1, hg.1], fun u v e ps h => ?_⟩
  obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hef, heg, hE, rfl⟩ := cexpand_tensor_inv h
  obtain rfl := eq_of_heq hE
  obtain ⟨rfl, h1⟩ := hf.2 _ _ ef pf hef
  obtain ⟨rfl, h2⟩ := hg.2 _ _ eg pg heg
  refine ⟨rfl, heq_of_eq ?_⟩
  simp only [Expr.value, eq_of_heq h1, eq_of_heq h2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **Two maps of value one between the same words agree as maps.** -/
theorem freeOK_of_valueOne {c c' : CExpr S} (h : ValueOne Dt X ws c) (h' : ValueOne Dt X ws c')
    (hw : ∀ (u v u' v' : List (Fin n)) (e : Expr S u v) (e' : Expr S u' v') (ps ps' : List ℕ),
      CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps) → CExpr.expandVars X ws c' = some (⟨u', v', e'⟩, ps') → u = u') :
    FreeOK Dt X ws c c' := by
  refine ⟨h.1, h'.1, fun u v u' v' e e' ps ps' hc hc' => ?_⟩
  obtain ⟨rfl, h1⟩ := h.2 _ _ e ps hc
  obtain ⟨rfl, h2⟩ := h'.2 _ _ e' ps' hc'
  obtain rfl := hw _ _ _ _ e e' ps ps' hc hc'
  exact ⟨rfl, rfl, h1.trans h2.symm⟩

/-- **The simulation after a map of value one**: a composite with a map of value one after the second expression is
simulated as the second expression. -/
theorem ptSim_comp_valueOne {A : Set (PlusVarKey → Option (Fin d))} {c c' I : CExpr S} {k k' : List PlusVarKey}
    (h : PTSim Dt X ws A c k c' k') (hI : ValueOne Dt X ws I) (cc : plusVarCount c' = k'.length) :
    PTSim Dt X ws A c k (.comp c' I) (k' ++ []) := by
  refine PTSim.trans_denTo Dt X ws h (fun u w e ps hc => ?_) (fun k hk => by simpa using hk)
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl, hden⟩ := den_comp_keys Dt hc k' [] cc
  obtain ⟨rfl, h1⟩ := hI.2 _ _ eg pg heg
  refine ⟨_, _, ef, pf, hef, rfl, rfl, fun ρ α => heq_of_eq ?_⟩
  rw [hden, keyCodesL_nil, Dt.den_free_one ρ (eq_of_heq h1), Matrix.one_mul]

/-- **The simulation of a composite whose second arm is simulated by a map of value one that expands**: it is
simulated as its first arm. -/
theorem ptSim_comp_idle {A : Set (PlusVarKey → Option (Fin d))} {x y D t : CExpr S}
    {kx ky kD kt : List PlusVarKey} (hx : PTSim Dt X ws A x kx D kD) (hy : PTSim Dt X ws A y ky t kt)
    (ht : ValueOne Dt X ws t) (hte : (CExpr.expandVars X ws t).isSome) (cx : plusVarCount x = kx.length) :
    PTSim Dt X ws A (.comp x y) (kx ++ ky) D kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨v, ef, eg, pf, pg, hef, heg, rfl, rfl, hden⟩ := den_comp_keys Dt hT kx ky cx
  obtain ⟨⟨⟨ut, vt, et⟩, pt⟩, het⟩ := Option.isSome_iff_exists.mp hte
  obtain ⟨rfl, rfl, hya, -⟩ := hy _ _ _ _ eg et pg pt heg het
  obtain ⟨hut, h1⟩ := ht.2 _ _ et pt het
  subst hut
  have hpt : pt = [] := ps_nil_of_expand het ht.1
  subst hpt
  obtain ⟨rfl, rfl, hxa, hxb⟩ := hx _ _ _ _ ef eD pf psD hef hD
  refine ⟨rfl, rfl, fun ρ α hα => ?_, hxb⟩
  rw [hden, eq_of_heq (hya ρ α hα), keyCodesL_nilCoords, Dt.den_free_one ρ (eq_of_heq h1), Matrix.one_mul]
  exact hxa ρ α hα

/-! ## Rewritings with the same summed terms -/

theorem DenTo.trans {c₁ c₂ c₃ : CExpr S} {k₁ k₂ k₃ : List PlusVarKey} (h₃ : DenTo Dt X ws c₃ k₃ c₂ k₂)
    (h₂ : DenTo Dt X ws c₂ k₂ c₁ k₁) : DenTo Dt X ws c₃ k₃ c₁ k₁ := by
  intro u v e ps h
  obtain ⟨u', v', e', ps', h', rfl, rfl, hd⟩ := h₃ u v e ps h
  obtain ⟨u'', v'', e'', ps'', h'', rfl, rfl, hd'⟩ := h₂ u v e' ps' h'
  exact ⟨_, _, e'', ps'', h'', rfl, rfl, fun ρ α => (hd ρ α).trans (hd' ρ α)⟩

/-- **A tensor product depends on its second arm through its summed terms.** -/
theorem denTo_tensor_right {f c c' : CExpr S} {kf k k' : List PlusVarKey} (h : DenTo Dt X ws c k c' k')
    (cf : plusVarCount f = kf.length) : DenTo Dt X ws (.tensor f c) (kf ++ k) (.tensor f c') (kf ++ k') := by
  intro u v e ps hc
  obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, rfl, hef, heg, hE, rfl⟩ := cexpand_tensor_inv hc
  obtain rfl := eq_of_heq hE
  obtain ⟨u₂', v₂', eg', pg', heg', rfl, rfl, hd⟩ := h _ _ eg pg heg
  have hex : CExpr.expandVars X ws (.tensor f c') =
      some (⟨u₁ ++ u₂, v₁ ++ v₂, Expr.tensor ef eg'⟩, armCoords (Expr.arity ef) pf pg') := by
    simp only [CExpr.expandVars, hef, heg']
    rfl
  refine ⟨_, _, _, _, hex, rfl, rfl, fun ρ α => heq_of_eq ?_⟩
  rw [den_tensor_of_expand Dt X ws hef heg kf k cf, den_tensor_of_expand Dt X ws hef heg' kf k' cf, eq_of_heq (hd ρ α)]

/-- **The identity of a port of the empty word before a tensor product** does not change the summed terms. -/
theorem denTo_tensor_empty_left {q : ℕ × Bool} (hq : portWordAt ws q = []) {c : CExpr S} (k : List PlusVarKey) :
    DenTo Dt X ws c k (.tensor (.identity q) c) ([] ++ k) := by
  intro u v e ps h
  have hI : CExpr.expandVars X ws (.identity q) =
      some (⟨(portWordAt ws q).map X.letterOf, (portWordAt ws q).map X.letterOf,
        Expr.id ((portWordAt ws q).map X.letterOf)⟩, []) := rfl
  have hex : CExpr.expandVars X ws (.tensor (.identity q) c) =
      some (⟨(portWordAt ws q).map X.letterOf ++ u, (portWordAt ws q).map X.letterOf ++ v,
        Expr.tensor (Expr.id ((portWordAt ws q).map X.letterOf)) e⟩,
        armCoords (Expr.arity (Expr.id (S := S) ((portWordAt ws q).map X.letterOf))) [] ps) := by
    simp only [CExpr.expandVars, h]
    rfl
  have hcodes := fun ρ α => keys_tensor_nodeCodes Dt hI h [] k rfl ρ α
  generalize hw : (portWordAt ws q).map X.letterOf = w at hI hex hcodes
  rw [hq] at hw
  subst hw
  refine ⟨_, _, _, _, hex, rfl, rfl, fun ρ α => heq_of_eq ?_⟩
  rw [hcodes ρ α, keyCodesL_nil]
  exact (den_tensor_nil_left Dt ρ (Expr.id []) e rfl _).symm

/-- **The associativity of tensor products** with the summed terms, the keys of the first two arms counting their
variables. -/
theorem denTo_tensor_assoc {f g h : CExpr S} {kf kg kh : List PlusVarKey} (cf : plusVarCount f = kf.length)
    (cg : plusVarCount g = kg.length) :
    DenTo Dt X ws (.tensor f (.tensor g h)) (kf ++ (kg ++ kh)) (.tensor (.tensor f g) h) (kf ++ (kg ++ kh)) := by
  intro u v e ps hc
  obtain ⟨u₁, v₁, u₂₃, v₂₃, ef, egh, pf, pgh, rfl, rfl, hef, hegh, hE, rfl⟩ := cexpand_tensor_inv hc
  obtain rfl := eq_of_heq hE
  obtain ⟨u₂, v₂, u₃, v₃, eg, eh, pg, ph, rfl, rfl, heg, heh, hE', rfl⟩ := cexpand_tensor_inv hegh
  obtain rfl := eq_of_heq hE'
  have hfg : CExpr.expandVars X ws (.tensor f g) =
      some (⟨u₁ ++ u₂, v₁ ++ v₂, Expr.tensor ef eg⟩, armCoords (Expr.arity ef) pf pg) := by
    simp only [CExpr.expandVars, hef, heg]
    rfl
  have hex : CExpr.expandVars X ws (.tensor (.tensor f g) h) =
      some (⟨(u₁ ++ u₂) ++ u₃, (v₁ ++ v₂) ++ v₃, Expr.tensor (Expr.tensor ef eg) eh⟩,
        armCoords (Expr.arity (Expr.tensor ef eg)) (armCoords (Expr.arity ef) pf pg) ph) := by
    simp only [CExpr.expandVars, hef, heg, heh]
    rfl
  refine ⟨_, _, _, _, hex, (List.append_assoc _ _ _).symm, (List.append_assoc _ _ _).symm, fun ρ α => ?_⟩
  have cfg : plusVarCount (.tensor f g) = (kf ++ kg).length := by simp [plusVarCount, cf, cg]
  have eA := keys_tensor_nodeCodes Dt hef hegh kf (kg ++ kh) cf ρ α
  rw [keys_tensor_nodeCodes Dt heg heh kg kh cg ρ α] at eA
  have eB := keys_tensor_nodeCodes Dt hfg heh (kf ++ kg) kh cfg ρ α
  rw [keys_tensor_nodeCodes Dt hef heg kf kg cf (leftLift Dt.σ v₃ ρ) α, ← leftLift_append, List.append_assoc kf kg kh] at eB
  rw [eA, eB]
  exact (denS_eq_parts Dt (denS_tensor_assoc Dt ρ ef eg eh _ _ _)).2.2.symm

end Generic

/-! ## At the parts of the expansion -/

section Parts

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature)

theorem valueOne_idPorts (ws' : WordProgram) : ∀ ps : List (ℕ × Bool), ValueOne Dt X ws' (Cat.idPorts ws ps)
  | [] => valueOne_identity Dt X ws' _
  | [_] => valueOne_identity Dt X ws' _
  | _ :: q :: ps => valueOne_tensor Dt X ws' (valueOne_identity Dt X ws' _) (valueOne_idPorts ws' (q :: ps))

/-- **The flattened composite of parts with no local tensor has value one.** -/
theorem valueOne_flatten (ws' : WordProgram) :
    ∀ t : Term Letter (Section14Composite.Piece P), t.atoms = 0 → ValueOne Dt X ws' (flatten Cat ws t)
  | .atom _, h => absurd h (by simp [Term.atoms])
  | .ident w, _ => valueOne_idPorts Cat ws Dt X ws' (Section14Composite.leafPorts Cat ws w)
  | .comp f g, h => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      exact valueOne_comp Dt X ws' (valueOne_flatten ws' f h.1) (valueOne_flatten ws' g h.2)
  | .tensor f g, h => by
      simp only [Term.atoms, Nat.add_eq_zero_iff] at h
      exact valueOne_tensor Dt X ws' (valueOne_flatten ws' f h.1) (valueOne_flatten ws' g h.2)

/-- **The words of the identity of a list of ports** are those of the ports. -/
theorem idPorts_words : ∀ (ps : List (ℕ × Bool)) {u v : List (Fin P.R.letters)} {e : Expr P.R.signature u v}
    {p : List ℕ}, CExpr.expandVars X (Cat.plusProgram ws) (Cat.idPorts ws ps) = some (⟨u, v, e⟩, p) →
      u = (Cat.pws ws ps).map X.letterOf
  | [], u, v, e, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hE, -⟩ := h
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      simp [word_emptyPort, PlusCatalogue.pws]
  | [q], u, v, e, p, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hE, -⟩ := h
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      simp [PlusCatalogue.pws]
  | q :: q' :: ps, u, v, e, p, h => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, -, hef, heg, -, -⟩ := cexpand_tensor_inv h
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hef
      obtain ⟨hE, -⟩ := hef
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      rw [idPorts_words (q' :: ps) heg]
      simp [PlusCatalogue.pws]

/-- **Two identities of lists of ports with the same words agree as maps.** -/
theorem freeOK_idPorts {ps qs : List (ℕ × Bool)} (h : Cat.pws ws ps = Cat.pws ws qs) :
    FreeOK Dt X (Cat.plusProgram ws) (Cat.idPorts ws ps) (Cat.idPorts ws qs) :=
  freeOK_of_valueOne Dt X _ (valueOne_idPorts Cat ws Dt X _ ps) (valueOne_idPorts Cat ws Dt X _ qs)
    fun _ _ _ _ _ _ _ _ hc hc' => by rw [idPorts_words Cat ws X ps hc, idPorts_words Cat ws X qs hc', h]

/-- **The identity of a port and the identity of a list of ports with the same words agree as maps.** -/
theorem freeOK_identity_idPorts {q : ℕ × Bool} {qs : List (ℕ × Bool)}
    (h : portWordAt (Cat.plusProgram ws) q = Cat.pws ws qs) :
    FreeOK Dt X (Cat.plusProgram ws) (.identity q) (Cat.idPorts ws qs) :=
  freeOK_of_valueOne Dt X _ (valueOne_identity Dt X _ q) (valueOne_idPorts Cat ws Dt X _ qs)
    fun _ _ _ _ _ _ _ _ hc hc' => by
      rw [idPorts_words Cat ws X qs hc', ← h]
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨hE, -⟩ := hc
      exact (Sigma.mk.inj_iff.mp hE).1.symm

/-- **The identity of a port and the identity of a list of ports beside the empty word** agree as maps. -/
theorem freeOK_identity_idPorts_empty {q : ℕ × Bool} {qs : List (ℕ × Bool)}
    (h : portWordAt (Cat.plusProgram ws) q = Cat.pws ws qs) :
    FreeOK Dt X (Cat.plusProgram ws) (.identity q)
      (.tensor (Cat.idPorts ws qs) (.identity (Cat.emptyAddr ws, false))) :=
  freeOK_of_valueOne Dt X _ (valueOne_identity Dt X _ q)
    (valueOne_tensor Dt X _ (valueOne_idPorts Cat ws Dt X _ qs) (valueOne_identity Dt X _ _))
    fun _ _ _ _ _ _ _ _ hc hc' => by
      obtain ⟨u₁, v₁, u₂, v₂, ef, eg, pf, pg, rfl, -, hef, heg, -, -⟩ := cexpand_tensor_inv hc'
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hc heg
      obtain ⟨hE, -⟩ := hc
      obtain ⟨hE', -⟩ := heg
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hE'
      rw [idPorts_words Cat ws X qs hef, word_emptyPort, ← h]
      simp

/-- **The term of the juxtaposition of two constructions (C1)** has the summed terms of the tensor product of their
terms, the keys of the first counting its variables. -/
theorem denTo_body_append (bb : Body Letter (Section14Composite.Piece P)) :
    ∀ (ba : Body Letter (Section14Composite.Piece P)) (Ka Kb : List PlusVarKey),
      plusVarCount (flatten Cat ws (Body.term (plusKinds Cat ws) ba)) = Ka.length →
        DenTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Body.term (plusKinds Cat ws) (ba.append bb))) (Ka ++ Kb)
          (.tensor (flatten Cat ws (Body.term (plusKinds Cat ws) ba)) (flatten Cat ws (Body.term (plusKinds Cat ws) bb)))
          (Ka ++ Kb)
  | .nil, Ka, Kb, hc => by
      have hK : Ka = [] := List.eq_nil_of_length_eq_zero hc.symm
      subst hK
      exact denTo_tensor_empty_left Dt X (Cat.plusProgram ws) (word_emptyPort (Cat := Cat) (ws := ws)) Kb
  | .disc δ r, Ka, Kb, hc => by
      have ih := denTo_body_append bb r
      exact denTo_body_step bb (flatten Cat ws (Disc.term (plusKinds Cat ws) δ)) r ih Ka Kb hc
  | .leg w r, Ka, Kb, hc => by
      have ih := denTo_body_append bb r
      exact denTo_body_step bb (flatten Cat ws (.ident w)) r ih Ka Kb hc
where
  denTo_body_step (bb : Body Letter (Section14Composite.Piece P)) (H : CExpr P.R.signature)
      (r : Body Letter (Section14Composite.Piece P))
      (ih : ∀ (K₂ Kb : List PlusVarKey), plusVarCount (flatten Cat ws (Body.term (plusKinds Cat ws) r)) = K₂.length →
        DenTo Dt X (Cat.plusProgram ws) (flatten Cat ws (Body.term (plusKinds Cat ws) (r.append bb))) (K₂ ++ Kb)
          (.tensor (flatten Cat ws (Body.term (plusKinds Cat ws) r)) (flatten Cat ws (Body.term (plusKinds Cat ws) bb)))
          (K₂ ++ Kb))
      (Ka Kb : List PlusVarKey)
      (hc : plusVarCount (CExpr.tensor H (flatten Cat ws (Body.term (plusKinds Cat ws) r))) = Ka.length) :
      DenTo Dt X (Cat.plusProgram ws) (.tensor H (flatten Cat ws (Body.term (plusKinds Cat ws) (r.append bb))))
        (Ka ++ Kb)
        (.tensor (.tensor H (flatten Cat ws (Body.term (plusKinds Cat ws) r)))
          (flatten Cat ws (Body.term (plusKinds Cat ws) bb))) (Ka ++ Kb) := by
    have hm : plusVarCount H = (Ka.take (plusVarCount H)).length := by
      simp only [plusVarCount] at hc
      simp [List.length_take]; omega
    have hr : plusVarCount (flatten Cat ws (Body.term (plusKinds Cat ws) r)) = (Ka.drop (plusVarCount H)).length := by
      simp only [plusVarCount] at hc
      simp [List.length_drop]; omega
    rw [← List.take_append_drop (plusVarCount H) Ka, List.append_assoc]
    exact (denTo_tensor_right Dt X _ (ih _ Kb hr) hm).trans Dt X _ (denTo_tensor_assoc Dt X _ hm hr)

end Parts

end SymPlGH.Paper.Section14Record
