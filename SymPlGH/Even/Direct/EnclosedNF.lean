module

public import SymPlGH.Even.Direct.EnclosedPieces

/-!
# The enclosed strands of the moves of the normal form

Lemma 14.23 (the rotation of a port past the factors, the
juxtaposition of two nodes, the owner of the fused node) and Lemma 14.23.

The moves of the normal form that cap no port word add a bounded number of enclosed strands to the maps of the nodes: a
rotation at most two, one for each letter of the factors, the transport of the factors enclosing none
(`enclosedCount_rotPay_le`, `enclosedCount_rotKNF_le`); a juxtaposition at most twenty-eight, those of the
normalization of the four factors and one for each of their letters (`enclosedCount_tensorPay_le`,
`enclosedCount_closeNF_le`); and the owner of a node at most two, one for each letter of its factors
(`enclosedCount_ownerRecipe_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {F : FuseAddrs}
  {ws : WordProgram} {pa : ℕ × Bool → ℕ} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  {word : ℕ → Word} {cross : List ℕ} {es : List ℕ} {S : ℕ × ℕ × ℕ → Prop}

/-- **A rotation adds at most two enclosed strands to the map of a node** (Section 14): the transport of the two
factors encloses none, and the rotation adds at most one for each letter of the factors. -/
theorem enclosedCount_rotPay_le (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {p : ℕ × Bool} {rest : List (ℕ × Bool)} (hrow : ∀ q ∈ p :: rest, q.1 ∈ es) {pay : NFPay K}
    {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S (p :: rest) pay V) (hw : pay.map.Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.rotPay F ws pa p rest pay).map ≤
      Expr.enclosedCount ws listOne tsrc pay.map + 2 := by
  obtain ⟨G', hN', -⟩ := NFRep.rot X fits pf hrow h
  obtain ⟨G, hN, hb, ha, -, -⟩ := h
  have hp : p.1 ∈ es := hrow p List.mem_cons_self
  have hwd : ∀ q ∈ p :: rest, ws.word (pa q) = portWord word q := fun q hq => pf.word q.1 (hrow q hq) q.2
  have hx : pa (p.1, !p.2) ∈ cross := pf.cross p.1 hp (!p.2)
  obtain ⟨oldX, basedX⟩ := fits.crossOld _ hx
  have hcb := X.factorOK_crossF hb oldX basedX
  have hca := X.factorOK_crossF ha oldX basedX
  have hT := (X.ndn_pairTransE fits hx hb ha).1
  have hn : (ws.word (pa p)).length = (word p.1).length := by
    rw [hwd p List.mem_cons_self, length_portWord]
  have hn' : (ws.word (pa (p.1, !p.2))).length = (word p.1).length := by
    rw [pf.word p.1 hp (!p.2), length_portWord]
  have hus : ((X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).flatMap ws.word).length =
      (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb)).length +
        (X.vacW (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)).length := by
    rw [List.flatMap_append, X.vacAddrs_words fits hcb, X.vacAddrs_words fits hca, List.length_append]
  have hc := Expr.enclosedCount_rotPastE_le (ws := ws) (listOne := listOne) (tsrc := tsrc) fits.empty hn hn'
    (us := X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)) (rs := rest.map pa)
    (T := X.pairTransE F ws (pa (p.1, !p.2)) pay.fb pay.fa) (J := pay.map)
    (by rw [Expr.srcLen_eq_length, hT.1, hus]; simp only [List.length_append]; omega)
    (by rw [Expr.tgtLen_eq_length, hT.2.1, Expr.srcLen_eq_length, hN.1.1]; simp only [List.length_append]; omega)
    (by rw [Expr.tgtLen_eq_length, hN.1.2.1]; simp only [List.map_cons, List.flatMap_cons, List.length_append, hn])
    (fun k hk => by
      rw [hus]
      exact X.eqvGen_conn_pairTransE listOne tsrc fits htr hx hb ha (by rw [hn']; exact hk))
    (X.within_rotPay hF hpa p rest hw) hN'.1.2.2.2
  have hTc := X.enclosedCount_pairTransE listOne tsrc fits htr hx hb ha
    (X.within_pairTransE hF (hpa _) pay.fb pay.fa)
  have hsJ : Expr.srcLen ws pay.map ≤ 2 := by
    rw [Expr.srcLen_eq_length, hN.1.1, List.length_append]
    have := X.length_vacW_le pay.fb
    have := X.length_vacW_le pay.fa
    omega
  show Expr.enclosedCount ws listOne tsrc (rotPastE F.e₀ (pa p) (pa (p.1, !p.2))
    (X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fb) ++
      X.vacAddrs F (X.crossF (ws.word (pa (p.1, !p.2))) pay.fa)) (rest.map pa)
    (X.pairTransE F ws (pa (p.1, !p.2)) pay.fb pay.fa) pay.map) ≤ _
  omega

/-- **Rotations add at most two enclosed strands each to the map of a node.** -/
theorem enclosedCount_rotKNF_le (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (htr : T.TransportContinues listOne tsrc) (hF : F.Below ws.length) (hpa : ∀ q, pa q < ws.length)
    {V : (ℕ → List ℕ) → K} :
    ∀ (k : ℕ) (x : List (ℕ × Bool) × NFPay K), (∀ q ∈ x.1, q.1 ∈ es) → T.NFRep X ws pa word S x.1 x.2 V →
      x.2.map.Within ws.length →
      Expr.enclosedCount ws listOne tsrc (X.rotKNF F ws pa k x).2.map ≤
        Expr.enclosedCount ws listOne tsrc x.2.map + 2 * k := by
  intro k
  induction k with
  | zero =>
    intro x _ _ _
    simp only [rotKNF, Nat.mul_zero, Nat.add_zero, le_refl]
  | succ k ih =>
    rintro ⟨_ | ⟨p, row⟩, pay⟩ hrow h hw
    · simp only [rotKNF]
      omega
    · rw [rotKNF]
      have hrow₀ : ∀ q ∈ p :: row, q.1 ∈ es := hrow
      have h₀ : T.NFRep X ws pa word S (p :: row) pay V := h
      have hw₀ : pay.map.Within ws.length := hw
      have hrow' : ∀ q ∈ row ++ [p], q.1 ∈ es := fun q hq =>
        hrow₀ q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
      have hrep' : T.NFRep X ws pa word S (row ++ [p]) (X.rotPay F ws pa p row pay) V := NFRep.rot X fits pf hrow₀ h₀
      have hw' : (X.rotPay F ws pa p row pay).map.Within ws.length := X.within_rotPay hF hpa p row hw₀
      have h₁ := X.enclosedCount_rotPay_le listOne tsrc fits pf htr hF hpa hrow₀ h₀ hw₀
      have h₂ : Expr.enclosedCount ws listOne tsrc
          (X.rotKNF F ws pa k (row ++ [p], X.rotPay F ws pa p row pay)).2.map ≤
          Expr.enclosedCount ws listOne tsrc (X.rotPay F ws pa p row pay).map + 2 * k :=
        ih (row ++ [p], X.rotPay F ws pa p row pay) hrow' hrep' hw'
      show Expr.enclosedCount ws listOne tsrc
        (X.rotKNF F ws pa k (row ++ [p], X.rotPay F ws pa p row pay)).2.map ≤
        Expr.enclosedCount ws listOne tsrc pay.map + 2 * (k + 1)
      omega

/-- **A juxtaposition adds at most twenty-eight enclosed strands to the maps of the two nodes** (Section 14): those
of the normalization of the four factors, and one for each of their letters. -/
theorem enclosedCount_tensorPay_le (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hF : F.Below ws.length) {row₁ row₂ : List (ℕ × Bool)} (hrow₁ : ∀ q ∈ row₁, q.1 ∈ es)
    {pay₁ pay₂ : NFPay K} {V₁ V₂ : (ℕ → List ℕ) → K} (h₁ : T.NFRep X ws pa word S row₁ pay₁ V₁)
    (h₂ : T.NFRep X ws pa word S row₂ pay₂ V₂) (hw₁ : pay₁.map.Within ws.length) (hw₂ : pay₂.map.Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.tensorPay F ws pay₁ pay₂).map ≤
      Expr.enclosedCount ws listOne tsrc pay₁.map + Expr.enclosedCount ws listOne tsrc pay₂.map + 28 := by
  obtain ⟨G, hN, -⟩ := NFRep.tensor X fits pf hrow₁ h₁ h₂
  obtain ⟨G₁, hN₁, hb₁, ha₁, -, -⟩ := h₁
  obtain ⟨G₂, hN₂, hb₂, ha₂, -, -⟩ := h₂
  have hL : FactorsOK T [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hb₁
    · exact ha₁
    · exact hb₂
    · exact ha₂
  have hty : (X.tensorPay F ws pay₁ pay₂).map.Typed ws := hN.1.2.2.2
  have hwT : (X.tensorPay F ws pay₁ pay₂).map.Within ws.length := X.within_tensorPay hF hw₁ hw₂
  have hc := Expr.enclosedCount_comp_le ws listOne tsrc hwT hty
  have hv := X.enclosedCount_vnormE_le listOne tsrc fits hF _ hL
  have ht := Expr.enclosedCount_tensor_le ws listOne tsrc (f := pay₁.map) (g := pay₂.map) hwT.2
  have hm := Expr.closedMiddle_le_tgtLen ws listOne tsrc
    (X.vnormE F ws [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true), (pay₂.fa, false)])
    (.tensor pay₁.map pay₂.map)
  have hlen : Expr.tgtLen ws (X.vnormE F ws [(pay₁.fb, true), (pay₁.fa, false), (pay₂.fb, true),
      (pay₂.fa, false)]) ≤ 4 := by
    rw [Expr.tgtLen_eq_length, hty.2.2]
    show ((pay₁.map.src ws ++ pay₂.map.src ws)).length ≤ 4
    rw [hN₁.1.1, hN₂.1.1]
    have := X.length_vacW_le pay₁.fb
    have := X.length_vacW_le pay₁.fa
    have := X.length_vacW_le pay₂.fb
    have := X.length_vacW_le pay₂.fa
    simp only [List.length_append]
    omega
  simp only [List.length_cons, List.length_nil] at hv
  change Expr.enclosedCount ws listOne tsrc (.comp (X.vnormE F ws [(pay₁.fb, true), (pay₁.fa, false),
    (pay₂.fb, true), (pay₂.fa, false)]) (.tensor pay₁.map pay₂.map)) ≤ _
  omega

/-- **The juxtaposition of nodes adds at most twenty-eight enclosed strands per node to their maps.** -/
theorem enclosedCount_closeNF_le (fits : T.FuseFits X F ws cross) (pf : PortsFit ws cross pa word es)
    (hF : F.Below ws.length) :
    ∀ nodes : List (List (ℕ × Bool) × NFPay K), (∀ x ∈ nodes, ∀ q ∈ x.1, q.1 ∈ es) →
      (∀ x ∈ nodes, ∃ V, T.NFRep X ws pa word S x.1 x.2 V) → (∀ x ∈ nodes, x.2.map.Within ws.length) →
      Expr.enclosedCount ws listOne tsrc (X.closeNF F ws nodes).2.map ≤
        (nodes.map fun x => Expr.enclosedCount ws listOne tsrc x.2.map).sum + 28 * nodes.length
  | [], _, _, _ => by
    simp only [closeNF, List.map_nil, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact (Expr.enclosedCount_identity ws listOne tsrc _).le
  | x :: xs, hes, hrep, hw => by
    obtain ⟨V, hV⟩ := hrep x List.mem_cons_self
    obtain ⟨V', hV'⟩ := X.nfRep_closeNF fits pf xs (fun y hy => hes y (List.mem_cons_of_mem _ hy))
      (fun y hy => hrep y (List.mem_cons_of_mem _ hy))
    have h₁ := X.enclosedCount_tensorPay_le listOne tsrc fits pf hF (hes x List.mem_cons_self) hV hV'
      (hw x List.mem_cons_self) (X.within_closeNF hF xs fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have h₂ := enclosedCount_closeNF_le fits pf hF xs (fun y hy => hes y (List.mem_cons_of_mem _ hy))
      (fun y hy => hrep y (List.mem_cons_of_mem _ hy)) (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    show Expr.enclosedCount ws listOne tsrc (X.tensorPay F ws x.2 (X.closeNF F ws xs).2).map ≤ _
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The owner of a node adds at most two enclosed strands to its map**, one for each letter of its factors. -/
theorem enclosedCount_ownerRecipe_le (fits : T.FuseFits X F ws cross) (hF : F.Below ws.length)
    {row : List (ℕ × Bool)} {pay : NFPay K} {V : (ℕ → List ℕ) → K} (h : T.NFRep X ws pa word S row pay V)
    (hw : pay.map.Within ws.length) :
    Expr.enclosedCount ws listOne tsrc (X.ownerRecipe F pay) ≤ Expr.enclosedCount ws listOne tsrc pay.map + 2 := by
  obtain ⟨G, hN, hb, ha, -, -⟩ := h
  have db := X.den_vexprE fits hb
  have da := X.den_vexprE fits ha
  have hwO : (X.ownerRecipe F pay).Within ws.length := X.within_ownerRecipe hF hw
  have hty : (X.ownerRecipe F pay).Typed ws :=
    ⟨⟨db.2.2.2, da.2.2.2⟩, hN.1.2.2.2, by
      show (X.vexprE F pay.fb).tgt ws ++ (X.vexprE F pay.fa).tgt ws = pay.map.src ws
      rw [db.2.1, da.2.1, hN.1.1]⟩
  have hc := Expr.enclosedCount_comp_le ws listOne tsrc hwO hty
  have hz := Expr.enclosedCount_tensor_le ws listOne tsrc hwO.1
  rw [X.enclosedCount_vexprE, X.enclosedCount_vexprE] at hz
  have hm := Expr.closedMiddle_le_tgtLen ws listOne tsrc (.tensor (X.vexprE F pay.fb) (X.vexprE F pay.fa)) pay.map
  have hlen : Expr.tgtLen ws (.tensor (X.vexprE F pay.fb) (X.vexprE F pay.fa)) ≤ 2 := by
    simp only [Expr.tgtLen]
    rw [Expr.tgtLen_eq_length, Expr.tgtLen_eq_length, db.2.1, da.2.1]
    have := X.length_vacW_le pay.fb
    have := X.length_vacW_le pay.fa
    omega
  change Expr.enclosedCount ws listOne tsrc (.comp (.tensor (X.vexprE F pay.fb) (X.vexprE F pay.fa)) pay.map) ≤ _
  omega

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
