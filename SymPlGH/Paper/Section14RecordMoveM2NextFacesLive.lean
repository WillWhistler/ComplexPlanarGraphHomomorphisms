module

public import SymPlGH.Paper.Section14RecordMoveM2NextFacesOuter
public import SymPlGH.Paper.Section14RecordMoveM2NextFacesLegless

/-!
# The faces of the cleaned state after the contraction without a closing (Lemma 14.8, proof of Lemma 14.23)

Without a closing the ghosts of the state after the contraction are legless, so its cleaning keeps the face data
(`clean₃_legless`). The outer face and the inner white faces of the cleaned state are then matched by the faces of the
record after the core of the contraction, in the order of the faces of the record before it
(`M2Run.next_faces_nd`), each by `M2Run.outer_match_nd` and `M2Run.white_match_nd`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- Two relations from one list, joined on their second lists. -/
theorem forall₂_join_left {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {S : β → γ → Prop} :
    ∀ {a : List α} {b : List β} {c : List γ}, List.Forall₂ P a b → List.Forall₂ Q a c →
      (∀ x y z, x ∈ a → y ∈ b → z ∈ c → P x y → Q x z → S y z) → List.Forall₂ S b c
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂, h =>
    .cons (h _ _ _ List.mem_cons_self List.mem_cons_self List.mem_cons_self h₁ h₂)
      (forall₂_join_left t₁ t₂ fun x y z hx hy hz => h x y z (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
        (List.mem_cons_of_mem _ hz))

theorem forall₂_map_both_m2f {β γ β' γ' : Type} {S : β' → γ' → Prop} (g : β → β') (k : γ → γ') :
    ∀ {b : List β} {c : List γ}, List.Forall₂ (fun y z => S (g y) (k z)) b c → List.Forall₂ S (b.map g) (c.map k)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons h (forall₂_map_both_m2f g k t)

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The faces of the cleaned state after the contraction without a closing** are matched by the faces of the record
after the core of the contraction: the outer face first, the inner white faces in some order. -/
theorem M2Run.next_faces_nd (hD : Denotes Kt K r nm st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hI : RunInv K r) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (R : M2Run Kt K letters decs PM r nm d st) {r₁ r₂ : Record} (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (h₂ : m2Core r₁ d = some r₂) (hnd : r₁.m2Dead d = false)
    (hRot : List.Forall₂ (fun f₀ f₁ : List ℕ × List (List RItem) × ℕ => f₁.1 = f₀.1 ∧ f₁.2.1 = f₀.2.1 ∧
      ∀ (Rm : List ℕ → ℂ) (t₀ : ℕ),
        (∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f₀)).map st.ltr) l →
          Rm (l.rotate t₀) = contentMap K r f₀.2.2 l) →
        ∃ t₁, (readingLegs r.program nm (Record.faceReading f₀)).rotate t₀ =
            (readingLegs r₁.program nm (r.m2View d f₁)).rotate t₁ ∧
          ∀ l, Valid K.A.dim ((readingLegs r₁.program nm (r.m2View d f₁)).map st.ltr) l →
            Rm (l.rotate t₁) = contentMap K r₁ f₁.2.2 l) r.faces r₁.faces)
    {m : ℕ} (e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃ Fin m)
    (he₃ : ∀ y, (e₃ y).val = rankBelow (r.graph.m2Keep (r.m2z d))
      (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) :
    ∃ outer inner, r₂.faces = outer :: inner ∧
      (∃ ds₀, (R.next.clean₃ Kt).pieces = [.face ds₀] ∧
        FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
          (R.next.clean₃ Kt).ltr outer ds₀ (R.next.clean₃ Kt).outerMap (R.next.clean₃ Kt).frame.outerReading) ∧
      ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ Kt).whites ∧
        List.Forall₂ (fun f (w : WRec _) =>
          FaceMatch K r₂ (r₁.m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ Kt).frame.dc.entry
            (R.next.clean₃ Kt).ltr f w.ds w.R ((R.next.clean₃ Kt).frame.dc.reading w.ds)) inner ws := by
  have hleg := R.next_leglessGhosts_nd hu hc hI.toCore (m2Dead_false hA hnd)
  have hKt := (OState.clean₃_legless Kt hleg).1
  obtain ⟨hS, -, htp, -, -, hltr, -, -⟩ := clean₃_kept Kt R.next
  have hltr' : (R.next.clean₃ Kt).ltr = st.ltr := hltr
  obtain ⟨outer₀, inner₀, hfs, ⟨ds₀, hp₀, hmo⟩, ws, hws, hF⟩ := R.hFaces
  have hds₀ : ds₀ = R.ds := by
    have := hp₀.symm.trans R.pieces
    simp only [List.cons.injEq, Piece.face.injEq, and_true] at this
    exact this
  subst hds₀
  rw [hfs] at hRot
  obtain ⟨outer₁, inner₁, ⟨ho₁, ho₁', hocont⟩, hRi, hf₁s⟩ := List.forall₂_cons_left_iff.mp hRot
  have hmem₀ : ∀ f ∈ outer₀ :: inner₀, f ∈ r.faces := fun f hf => hfs ▸ hf
  have hmem₁ : ∀ f ∈ outer₁ :: inner₁, f ∈ r₁.faces := fun f hf => hf₁s ▸ hf
  refine ⟨r₁.m2Face d outer₁, inner₁.map (r₁.m2Face d), by rw [m2Core_faces_eq h₂, hf₁s]; rfl, ?_, ?_⟩
  · exact R.outer_match_nd hD hu hI hK laws hA hI₁ h₂ hnd e₃ he₃ hKt hS hltr' htp (hmem₀ _ List.mem_cons_self)
      (hmem₁ _ List.mem_cons_self) ho₁ ho₁' hocont hmo
  · refine ⟨ws.map (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys), ?_, ?_⟩
    · rw [hKt.whites]
      have e : R.next.whites = st.whites.map (m2WhiteImage st R.c R.x₀ R.move₁ R.yf R.ys) := m2_whites_strip _ _ _ _ _ _ _
      rw [e]
      exact hws.map _
    · refine forall₂_map_both_m2f _ _ (forall₂_join_left hRi hF fun f₀ f₁ w hf₀ hf₁ hw hP hQ => ?_)
      exact R.white_match_nd hD hu hI hK laws hA hI₁ h₂ hnd e₃ he₃ hKt hS hltr'
        (hmem₀ _ (List.mem_cons_of_mem _ hf₀)) (hmem₁ _ (List.mem_cons_of_mem _ hf₁)) hP.1 hP.2.1 hP.2.2
        (hws.subset hw) hQ

end SymPlGH.Paper.Section14Record
