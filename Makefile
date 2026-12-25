.PHONY: check report verify verify-manuscript
check: verify-manuscript
	python3 scripts/audit.py
	python3 scripts/render.py
	python3 scripts/test.py


report:
	python3 scripts/render.py

verify: verify-manuscript
	python3 scripts/render.py --check
	python3 scripts/test.py

verify-manuscript:
	python3 scripts/test_manuscript.py
