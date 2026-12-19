import Target
import TensorBound

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨dA,dB,ρ,hp,ht,ha,hl⟩ := h
  exact AMC.no_limit ρ hp ht ha hl
